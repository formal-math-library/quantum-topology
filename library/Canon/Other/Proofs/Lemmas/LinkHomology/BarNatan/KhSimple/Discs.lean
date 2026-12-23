import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.CloseUp
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ClosedTorus

/-!
# The top degree between two smoothings

When each boundary curve bounds a disc of its own, a cobordism has the largest degree that one
without spheres can have. Modulo S, T and 4Tu the cobordisms of that degree are its multiples: a
sphere kills, a torus is worth `2`, and nothing else remains but the discs. Identities of pairings,
saddles between pairings, births and deaths beside a pairing are of this kind.
-/

set_option synthInstance.maxSize 1024

namespace Canon.BarNatan

open Cobordism ComponentData Sum

variable {n : ℕ} {S T : Smoothing n} {k : Type*} [CommRing k]

namespace Cobordism

/-- Every component is a disc without dots. -/
def IsDiscs (f : Cobordism S T) : Prop :=
  ∀ p ∈ f.components, p.IsDisc ∧ p.dots = 0

variable {f g : Cobordism S T}

theorem IsDiscs.isUndotted (hf : f.IsDiscs) : f.IsUndotted :=
  fun p hp => (hf p hp).2

/-- Seen from the curves, discs are caps. -/
theorem IsDiscs.closeUp (hf : f.IsDiscs) {q} (hq : q ∈ f.closeUp.components) :
    q.boundary.card = 1 ∧ q.degree = 1 ∧ q.dots = 0 := by
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
  obtain ⟨⟨-, hb, hdeg⟩, hd⟩ := hf p hp
  have h₁ := (f.isSurface p hp).two_mul_numArcs
  refine ⟨ComponentData.IsSurface.card_closeUp.trans hb, ?_, hd⟩
  show p.degree + p.numArcs = 1
  omega

/-- The degrees seen from the curves add up to that of the cobordism and the arcs of the
source. -/
theorem sum_degree_closeUp (f : Cobordism S T) :
    (f.closeUp.components.map ComponentData.degree).sum =
      (f.components.map ComponentData.degree).sum +
        (Finset.univ.filter fun i => i < S.arc i).card := by
  have harcs : (f.components.map ComponentData.numArcs).sum =
      (Finset.univ.filter fun i => i < S.arc i).card := by
    refine sum_card_eq_card f.components (fun p => (walls p).filter fun i => i < S.arc i) _
      (fun p _ => Finset.monotone_filter_left _ (Finset.subset_univ _)) fun i hi => ?_
    rw [← f.countP_eq_one (inr (inr i))]
    exact Multiset.countP_congr rfl fun p _ =>
      by simp [mem_walls, (Finset.mem_filter.1 hi).2]
  rw [Cobordism.closeUp, Multiset.map_map, ← harcs, Nat.cast_multiset_sum, Multiset.map_map,
    ← Multiset.sum_map_add]
  rfl

/-- Seen from the curves, each curve lies on one component. -/
theorem sum_card_closeUp (f : Cobordism S T) :
    (f.closeUp.components.map fun q => (q.boundary.card : ℤ)).sum =
      Fintype.card (Atom (Smoothing.ofCircles (BoundaryCurve S T)) Smoothing.empty) := by
  have h := sum_card_eq_card f.closeUp.components (fun q => q.boundary) Finset.univ
    (fun _ _ => Finset.subset_univ _) fun a _ => f.closeUp.countP_eq_one a
  rw [Fintype.card, ← h, Nat.cast_multiset_sum, Multiset.map_map]
  rfl

/-- Without spheres a component has at most the degree of discs on its curves. -/
theorem degree_closeUp_le {p : ComponentData (Atom S T)} (hp : p.IsSurface)
    (hs : p.boundary = ∅ → p.degree ≤ 0) : p.closeUp.degree ≤ p.closeUp.boundary.card := by
  have h₁ := hp.two_mul_numArcs
  obtain ⟨-, g, hg⟩ := hp
  have h₂ := ComponentData.IsSurface.card_closeUp (p := p)
  show p.degree + p.numArcs ≤ _
  rcases p.boundary.eq_empty_or_nonempty with h | h
  · have hw : walls p = ∅ := by ext i; simp [mem_walls, h]
    have := hs h
    simp only [hw, Finset.card_empty] at h₁
    omega
  · have : 0 < p.closeUp.boundary.card := (h.image _).card_pos
    omega

/-- A cobordism without spheres of the degree of discs has that degree on each component. -/
theorem IsDiscs.degree_closeUp_eq (hf : f.IsDiscs)
    (hdeg : (g.components.map ComponentData.degree).sum =
      (f.components.map ComponentData.degree).sum)
    (hs : ∀ p ∈ g.components, p.boundary = ∅ → p.degree ≤ 0) {p} (hp : p ∈ g.components) :
    p.closeUp.degree = p.closeUp.boundary.card := by
  by_contra hlt
  have hle : ∀ q ∈ g.components, q.closeUp.degree ≤ (q.closeUp.boundary.card : ℤ) := fun q hq =>
    degree_closeUp_le (g.isSurface q hq) (hs q hq)
  have h₃ : (f.closeUp.components.map ComponentData.degree).sum =
      (f.closeUp.components.map fun q => (q.boundary.card : ℤ)).sum :=
    congrArg _ (Multiset.map_congr rfl fun q hq => by simp [hf.closeUp hq])
  have h₄ : (g.closeUp.components.map ComponentData.degree).sum <
      (g.closeUp.components.map fun q => (q.boundary.card : ℤ)).sum := by
    rw [Cobordism.closeUp, Multiset.map_map, Multiset.map_map]
    exact Multiset.sum_lt_sum hle ⟨p, hp, lt_of_le_of_ne (hle p hp) hlt⟩
  rw [f.sum_card_closeUp, f.sum_degree_closeUp] at h₃
  rw [g.sum_card_closeUp, g.sum_degree_closeUp] at h₄
  omega

/-- Discs are the only cobordism without closed components of their degree. -/
theorem IsDiscs.eq_of_degree (hf : f.IsDiscs) (hg : g.IsUndotted)
    (hne : ∀ p ∈ g.components, p.boundary.Nonempty)
    (hdeg : (g.components.map ComponentData.degree).sum =
      (f.components.map ComponentData.degree).sum) : g = f := by
  have htight : ∀ p ∈ g.components, p.closeUp.degree = p.closeUp.boundary.card := fun p hp =>
    hf.degree_closeUp_eq hdeg (fun q hq h => absurd h (hne q hq).ne_empty) hp
  have hcap : ∀ q ∈ g.closeUp.components, q.boundary.card = 1 ∧ q.degree = 1 ∧ q.dots = 0 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
    obtain ⟨g', hg'⟩ := (ComponentData.isSurface_zero_iff _).1 (g.closeUp.isSurface _ hq)
    have := htight p hp
    have : 0 < p.closeUp.boundary.card := ((hne p hp).image _).card_pos
    exact ⟨by omega, by omega, hg p hp⟩
  refine closeUp_injective (Cobordism.ext (eq_of_forall_mem g.closeUp.countP_eq_one
    f.closeUp.countP_eq_one (fun q hq => Finset.card_pos.1 (by simp [hcap q hq]))
    (fun q hq => Finset.card_pos.1 (by simp [hf.closeUp hq])) fun q hq => ?_))
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (hcap q hq).1
  obtain ⟨r, hr, har⟩ := Multiset.countP_pos.1 (by
    rw [f.closeUp.countP_eq_one a]; exact Nat.one_pos)
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (hf.closeUp hr).1
  obtain rfl : a = b := by simpa [hb] using har
  rwa [show q = r from ComponentData.ext (ha.trans hb.symm)
    ((hcap q hq).2.1.trans (hf.closeUp hr).2.1.symm)
    ((hcap q hq).2.2.trans (hf.closeUp hr).2.2.symm)]

/-- An undotted cobordism of the degree of discs is a multiple of them modulo S, T and 4Tu. -/
theorem IsDiscs.exists_localClass_eq_smul (hf : f.IsDiscs) (hg : g.IsUndotted)
    (hdeg : (g.components.map ComponentData.degree).sum =
      (f.components.map ComponentData.degree).sum) :
    ∃ c : k, localClass (localRelations k) g = c • localClass (localRelations k) f := by
  induction hN : g.components.card using Nat.strong_induction_on generalizing g with
  | _ N ih => ?_
  by_cases hclosed : ∃ p ∈ g.components, p.boundary = ∅
  · obtain ⟨p, hp, hpe⟩ := hclosed
    have hgenus : ∀ q ∈ g.components, q.boundary = ∅ → ∃ g' : ℕ, q.degree = 2 - 2 * (g' : ℤ) :=
      fun q hq hqe => by
        obtain ⟨-, g', hg'⟩ := g.isSurface q hq
        have hw : walls q = ∅ := by ext i; simp [mem_walls, hqe]
        refine ⟨g', ?_⟩
        rw [boundaryCircles_eq_card_image, hqe, hw] at hg'
        simp only [Finset.image_empty, Finset.card_empty] at hg'
        omega
    obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem hp
    by_cases hsphere : ∃ q ∈ g.components, q.boundary = ∅ ∧ 0 < q.degree
    · obtain ⟨q, hq, hqe, hq2⟩ := hsphere
      obtain ⟨g', hg'⟩ := hgenus q hq hqe
      obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hq
      let h : Cobordism S T := ⟨s, fun a => by
        have := g.countP_eq_one a
        rwa [hs, Multiset.countP_cons_of_neg _ (by simp [hqe])] at this,
        fun x hx => g.isSurface x (hs ▸ Multiset.mem_cons_of_mem hx)⟩
      refine ⟨0, ?_⟩
      rw [zero_smul]
      refine localClass_eq_zero_of_sphere h g ?_
      rw [hs, show q = ⟨∅, 2, 0⟩ from ComponentData.ext hqe (by dsimp only; omega) (hg q hq)]
    · push Not at hsphere
      have hp0 : p.degree = 0 := by
        have := hf.degree_closeUp_eq hdeg hsphere hp
        have hw : p.numArcs = 0 := by
          rw [numArcs, Finset.card_eq_zero]; ext i; simp [mem_walls, hpe]
        simp only [ComponentData.closeUp, hw, hpe, Finset.image_empty, Finset.card_empty] at this
        omega
      let h : Cobordism S T := ⟨r, fun a => by
        have := g.countP_eq_one a
        rwa [hr, Multiset.countP_cons_of_neg _ (by simp [hpe])] at this,
        fun x hx => g.isSurface x (hr ▸ Multiset.mem_cons_of_mem hx)⟩
      obtain ⟨c, hc⟩ := ih r.card (by rw [← hN, hr, Multiset.card_cons]; omega)
        (g := h) (fun x hx => hg x (hr ▸ Multiset.mem_cons_of_mem hx))
        (by rw [← hdeg, hr, Multiset.map_cons, Multiset.sum_cons, hp0, zero_add]) rfl
      refine ⟨2 * c, ?_⟩
      rw [localClass_eq_two_smul_of_torus h g (by
        rw [hr, show p = ⟨∅, 0, 0⟩ from ComponentData.ext hpe hp0 (hg p hp)]), hc, smul_smul]
  · push Not at hclosed
    exact ⟨1, by rw [one_smul, hf.eq_of_degree hg hclosed hdeg]⟩

/-- Only zero kills discs. -/
theorem IsDiscs.eq_zero_of_smul (hf : f.IsDiscs) {c : k}
    (h : c • localClass (localRelations k) f = 0) : c = 0 := by
  refine eq_zero_of_smul_localClass hf.isUndotted (fun p hp => ?_) (fun p hp => ?_) h
  · have := (hf p hp).1.2.1
    rw [boundaryCircles_eq_card_image] at this
    exact Finset.Nonempty.of_image (Finset.card_pos.1 (this ▸ one_pos))
  · obtain ⟨⟨-, hb, hdeg⟩, -⟩ := hf p hp
    have h₁ := (f.isSurface p hp).two_mul_numArcs
    omega

/-- On a smoothing without circles the identity consists of discs. -/
theorem isDiscs_id [IsEmpty S.Circle] : (Cobordism.id S).IsDiscs := by
  intro p hp
  refine ⟨?_, isUndotted_id S p hp⟩
  obtain ⟨hclosed, -⟩ := (Cobordism.id S).isSurface p hp
  rcases Multiset.mem_add.1 hp with hp' | hp' <;> obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hp'
  · exact isEmptyElim i
  · have hw : walls (curtain (S := S) i) = {i, S.arc i} := by ext; simp [walls, curtain]
    have h₁ : (curtain (S := S) i).boundary.toLeft = ∅ := Finset.eq_empty_of_isEmpty _
    have h₂ : (curtain (S := S) i).boundary.toRight.toLeft = ∅ := Finset.eq_empty_of_isEmpty _
    have h₃ : closureUnder S.arc S.arc (S.arc i) = closureUnder S.arc S.arc i := by
      rw [← orbitSet_pair, orbitSet_eq_iff]
      exact .symm _ _ (.rel _ _ ⟨S.arc, by simp, rfl⟩)
    refine ⟨hclosed, ?_, ?_⟩
    · simp [boundaryCircles, hw, h₁, h₂, h₃]
    · simp [hw, Finset.card_pair (S.arc_ne i).symm, show (curtain (S := S) i).degree = 0 from rfl]

end Cobordism

end Canon.BarNatan
