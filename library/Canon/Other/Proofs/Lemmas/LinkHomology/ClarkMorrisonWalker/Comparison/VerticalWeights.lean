import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.CrossingStack

/-!
# Surfaces with vertical seams and Euler characteristic zero

Let every seam of a surface lead from one end to the other, every region have boundary and no
region meet the ends in one circle alone. An interval stays at its end, so a boundary curve with
sides of marks has at least four of them, and no region has positive degree. Hence, if the Euler
characteristic is zero, all regions have degree zero.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.region_degree_eq_zero_of_vertical`;
* `ClarkMorrisonWalker.region_degree_eq_zero_stateSurface_crossingMate`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology Function Sum

namespace DisorientedSurface

variable {S T : DisorientedSmoothing} (Y : DisorientedSurface S T)

theorem isLeft_boundaryInterval (x : BoundarySide S T) :
    (boundaryInterval S T x).1.isLeft = x.1.isLeft := by
  rcases x with ⟨m | m, b⟩ <;> rfl

variable (hseam : Surjective Y.seamOf) (hvert : ∀ m, (Y.mate m).isLeft = !m.isLeft)

include hseam hvert in
/-- A region on a side of a vertical seam has at least four sides of marks: that side at both
ends of the seam, and their partners along intervals. -/
theorem four_le_card_regionSides {p : ComponentData (SurfaceAtom S T Y.Seam)} (hp : p ∈ Y.regions)
    {z : Y.Seam} {b : Bool} (hz : inr (inr (z, b)) ∈ p.boundary) :
    4 ≤ (regionSides Y.seamOf p).card := by
  obtain ⟨m, rfl⟩ := hseam z
  have hx : (m, b) ∈ regionSides Y.seamOf p := Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩
  have hx' : (Y.mate m, b) ∈ regionSides Y.seamOf p :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [sideAtom, Y.seamOf_mate]⟩
  have hne : ∀ x : BoundarySide S T, boundaryInterval S T x ≠ x := fun x =>
    (DisorientedSmoothing.disjointUnion S T).interval_ne x
  have h1 : ∀ u v : BoundarySide S T, v.1.isLeft = !u.1.isLeft → u ≠ v := fun u v h e =>
    Bool.not_ne_self u.1.isLeft (by rw [← h, e])
  refine le_trans (le_of_eq ?_) (Finset.card_le_card (s := {(m, b), boundaryInterval S T (m, b),
    (Y.mate m, b), boundaryInterval S T (Y.mate m, b)}) fun x hx₁ => ?_)
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair (hne _).symm]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h1 _ _ (by rw [isLeft_boundaryInterval]; exact hvert m),
        h1 _ _ (by rw [isLeft_boundaryInterval, isLeft_boundaryInterval]; exact hvert m)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(hne _).symm, h1 _ _ (hvert m),
        h1 _ _ (by rw [isLeft_boundaryInterval]; exact hvert m)⟩
  · have hclosed := (Y.isRegion p hp).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁
    rcases hx₁ with rfl | rfl | rfl | rfl
    exacts [hx, hclosed _ hx, hx', hclosed _ hx']

/-- An atom that is a circle of an end is a boundary curve by itself. -/
theorem eq_of_mem_boundaryCurve {a a' : SurfaceAtom S T Y.Seam}
    (ha : ∀ z b, a ≠ inr (inr (z, b))) (h : a' ∈ boundaryCurve Y.seamOf a) : a' = a := by
  have key : ∀ u v, Relation.EqvGen (IntervalStep Y.seamOf) u v → (u = a ↔ v = a) := by
    intro u v huv
    induction huv with
    | rel u v h =>
      obtain ⟨x, rfl, rfl⟩ := h
      exact iff_of_false (Ne.symm (ha _ _)) (Ne.symm (ha _ _))
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (key _ _ (Finset.mem_filter.1 h).2).1 rfl

include hseam hvert in
/-- No region of a surface with vertical seams has positive degree, if regions have boundary and
none meets the ends in one circle alone. -/
theorem region_degree_nonpos_of_vertical {p : ComponentData (SurfaceAtom S T Y.Seam)}
    (hp : p ∈ Y.regions) (hne : p.boundary.Nonempty)
    (hcirc : ∀ a ∈ p.boundary, (∀ z b, a ≠ inr (inr (z, b))) → ∃ a' ∈ p.boundary, a' ≠ a) :
    p.degree ≤ 0 := by
  obtain ⟨-, g, hg⟩ := Y.isRegion p hp
  have hb : 1 ≤ (p.boundary.image (boundaryCurve Y.seamOf)).card :=
    Finset.card_pos.2 (hne.image _)
  by_cases hs : ∃ z b, inr (inr (z, b)) ∈ p.boundary
  · obtain ⟨z, b, hzb⟩ := hs
    have := Y.four_le_card_regionSides hseam hvert hp hzb
    omega
  · simp only [not_exists] at hs
    have hcircle : ∀ a ∈ p.boundary, ∀ z b, a ≠ inr (inr (z, b)) := fun a ha z b e =>
      hs z b (e ▸ ha)
    obtain ⟨a, ha⟩ := hne
    obtain ⟨a', ha', hne'⟩ := hcirc a ha (hcircle a ha)
    have : 1 < (p.boundary.image (boundaryCurve Y.seamOf)).card :=
      Finset.one_lt_card.2 ⟨_, Finset.mem_image_of_mem _ ha, _, Finset.mem_image_of_mem _ ha',
        fun e => hne' (Y.eq_of_mem_boundaryCurve (hcircle a ha) (e ▸ Finset.mem_filter.2
          ⟨Finset.mem_univ _, .refl _⟩))⟩
    omega

include hseam hvert in
/-- All regions of such a surface have degree zero if their degrees add up to zero. -/
theorem region_degree_eq_zero_of_vertical (hne : ∀ p ∈ Y.regions, p.boundary.Nonempty)
    (hcirc : ∀ p ∈ Y.regions, ∀ a ∈ p.boundary, (∀ z b, a ≠ inr (inr (z, b))) →
      ∃ a' ∈ p.boundary, a' ≠ a)
    (hsum : (Y.regions.map ComponentData.degree).sum = 0)
    {p : ComponentData (SurfaceAtom S T Y.Seam)} (hp : p ∈ Y.regions) : p.degree = 0 := by
  have hle : ∀ q ∈ Y.regions, q.degree ≤ 0 := fun q hq =>
    Y.region_degree_nonpos_of_vertical hseam hvert hq (hne q hq) (hcirc q hq)
  obtain ⟨F, hF⟩ := Multiset.exists_cons_of_mem hp
  rw [hF, Multiset.map_cons, Multiset.sum_cons] at hsum
  have hrest : (F.map ComponentData.degree).sum ≤ 0 := by
    refine (Multiset.sum_map_le_sum_map _ (fun _ => 0) fun q hq => ?_).trans_eq (by simp)
    exact hle q (hF ▸ Multiset.mem_cons_of_mem hq)
  linarith [hle p hp]

end DisorientedSurface

open DisorientedSurface

variable {D D' : LinkDiagram} {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}
  {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
  {join : EndPoint D D' → EndPoint D D' → Prop}

/-- Between states disoriented at the same crossings, all regions of a surface with vertical
seams, of Euler characteristic zero, have degree zero, if joins reach every circle without marks
from the other end. -/
theorem region_degree_eq_zero_stateSurface_crossingMate
    (hdis : ∀ c, IsDisorientedAt D' B' (σ c) ↔ IsDisorientedAt D B c)
    (hlower : ∀ s, ∃ p q, join (inl p) (inr q) ∧ LiesOn D B p (inl s))
    (hupper : ∀ s, ∃ p q, join (inl p) (inr q) ∧ LiesOn D' B' q (inl s))
    (hsum : (stateSurface (isSeamPairing_crossingMate σ B B') join).eulerChar = 0)
    {P : ComponentData (SurfaceAtom (disorientedSmoothing D B) (disorientedSmoothing D' B')
      (stateSurface (isSeamPairing_crossingMate σ B B') join).Seam)}
    (hP : P ∈ (stateSurface (isSeamPairing_crossingMate σ B B') join).regions) : P.degree = 0 := by
  have h := isSeamPairing_crossingMate σ B B'
  refine region_degree_eq_zero_of_vertical (stateSurface (isSeamPairing_crossingMate σ B B') join)
    (fun z => ⟨z.1, dif_pos z.2⟩) ?_ ?_ ?_ ?_ hP
  · intro m
    refine (congrArg isLeft (mate_stateSurface h join m)).trans ?_
    rcases m with ⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩
    · exact congrArg isLeft (crossingMate_inl_of_dis hc ((hdis c).2 hc) t)
    · obtain ⟨d, rfl⟩ := σ.surjective c
      exact congrArg isLeft (crossingMate_inr_of_dis hc ((hdis d).1 hc) t)
  · intro R hR
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hR
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (show q ∈ Finset.image _ _ from hq)
    exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  · intro R hR a ha hcirc
    obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hR
    obtain rfl := (Finset.mem_filter.1 ha).2
    set link := fun u v => ∃ p q a b, join p q ∧ EndLiesOn B B' p a ∧ EndLiesOn B B' q b ∧
      endAtom B B' h.seamOf a = u ∧ endAtom B B' h.seamOf b = v
    -- linked atoms are on one region
    have hlink : ∀ {p q c d}, join (inl p) (inr q) → LiesOn D B p c → LiesOn D' B' q d →
        linkPiece h.seamOf link (endAtom B B' h.seamOf (inl c)) =
          linkPiece h.seamOf link (endAtom B B' h.seamOf (inr d)) := by
      intro p q c d hj hc hd
      ext x
      simp only [linkPiece, Finset.mem_filter, Finset.mem_univ, true_and]
      have e : Relation.EqvGen (fun u v => IntervalStep h.seamOf u v ∨ link u v)
          (endAtom B B' h.seamOf (inl c)) (endAtom B B' h.seamOf (inr d)) :=
        .rel _ _ (.inr ⟨inl p, inr q, inl c, inr d, hj, hc, hd, rfl, rfl⟩)
      exact ⟨fun hx => .trans _ _ _ (.symm _ _ e) hx, fun hx => .trans _ _ _ e hx⟩
    rcases a with s | s | ⟨z, b⟩
    · obtain ⟨p, q, hj, hs⟩ := hlower s
      obtain ⟨d, hd⟩ := exists_liesOn B' q
      exact ⟨endAtom B B' h.seamOf (inr d),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (hlink hj hs hd).symm⟩,
        fun e => by rcases d with d | d <;> exact absurd e (by simp [endAtom])⟩
    · obtain ⟨p, q, hj, hs⟩ := hupper s
      obtain ⟨c, hc⟩ := exists_liesOn B p
      exact ⟨endAtom B B' h.seamOf (inl c),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hlink hj hc hs⟩,
        fun e => by rcases c with c | c <;> exact absurd e (by simp [endAtom])⟩
    · exact absurd rfl (hcirc z b)
  · rw [← four_mul_eulerChar, hsum, mul_zero]

end Canon.ClarkMorrisonWalker

end
