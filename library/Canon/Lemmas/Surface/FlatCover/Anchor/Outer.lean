/-
Outer sides of leaves which a deck transformation does not separate.
-/
import Canon.Lemmas.Surface.FlatCover.Anchor.Leaves

/-!
# Outer sides

A leaf which is not separated has both ends of the deck transformation on one side; the other
one is its outer side.  Outer sides of two leaves are nested or disjoint.  Two leaves are joined
when a third has its outer side containing both theirs; this is an equivalence relation, and no
leaf is joined to its translate.

* `Surface.FlatCover.outer`, `Surface.FlatCover.Joined`: the two notions.
* `Surface.FlatCover.exists_outer`: the outer side is a side.
* `Surface.FlatCover.outer_subset_of_mem`: a leaf on an outer side has a smaller one.
* `Surface.FlatCover.Joined.trans`, `not_joined_smul`.
-/

open Complex Filter Topology Set

namespace Surface.FlatCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {γ : G}
  {D : FlatCover G X} {l l' l'' : ℝ → X}

/-- The points off a set whose side does not hold both ends. -/
def outer (γ : G) (L : Set X) : Set X :=
  {x | x ∉ L ∧ ¬ EndsBeside γ L x}

/-- Two leaves have their outer sides inside the outer side of one leaf. -/
def Joined (D : FlatCover G X) (γ : G) (l l' : ℝ → X) : Prop :=
  ∃ l'', D.IsHSeg l'' univ ∧ outer γ (range l) ∪ outer γ (range l') ⊆ outer γ (range l'')

/-- Being joined does not depend on the order. -/
theorem Joined.symm (h : D.Joined γ l l') : D.Joined γ l' l :=
  let ⟨l'', hl'', hsub⟩ := h
  ⟨l'', hl'', union_comm (outer γ (range l)) _ ▸ hsub⟩

/-- A leaf with a smaller outer side is joined to the larger one. -/
theorem joined_of_subset (hl' : D.IsHSeg l' univ)
    (h : outer γ (range l) ⊆ outer γ (range l')) : D.Joined γ l l' :=
  ⟨l', hl', union_subset h Subset.rfl⟩

/-- The outer side of a translate by the transformation contains the translate of the outer
side. -/
theorem image_outer_subset [ContinuousConstSMul G X] (L : Set X) :
    (γ • ·) '' outer γ L ⊆ outer γ ((γ • ·) '' L) := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨fun ⟨y, hy, he⟩ => hx.1 (MulAction.injective γ he ▸ hy), fun h => hx.2 ?_⟩
  simpa [image_image] using h.conj γ⁻¹

variable [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
  [ContinuousConstSMul G X]

/-- **The outer side.** A leaf which is not separated has the two ends on one side, and the other
side is the outer one. -/
theorem exists_outer (P : D.IsIrreducible) (hl : D.IsHSeg l univ) (hγ : ¬ IsOfFinOrder γ)
    (hns : ¬ Separates γ (range l)) :
    ∃ I, IsSidePair (range l) I (outer γ (range l)) ∧
      ∀ y, EndsIn γ y I ∧ EndsIn γ⁻¹ y I := by
  obtain ⟨U, V, h⟩ := exists_isSidePair P hl
  suffices key : ∀ {U V : Set X}, IsSidePair (range l) U V → ∀ x ∈ U,
      EndsBeside γ (range l) x → outer γ (range l) = V ∧ ∀ y, EndsIn γ y U ∧ EndsIn γ⁻¹ y U by
    obtain ⟨x, hx, hb⟩ := (separates_or_endsBeside P hl hγ).resolve_left hns
    rcases (h.union_eq.symm.subset hx : x ∈ U ∪ V) with g | g
    · obtain ⟨e, he⟩ := key h x g hb
      exact ⟨U, e ▸ h, he⟩
    · obtain ⟨e, he⟩ := key h.symm x g hb
      exact ⟨V, e ▸ h.symm, he⟩
  intro U V h x hx hb
  have hU : ∀ z ∈ U, EndsBeside γ (range l) z := fun z hz =>
    hb.mono (by rw [h.connectedComponentIn_eq hx, h.connectedComponentIn_eq hz])
  refine ⟨Subset.antisymm (fun z hz => ?_) fun z hz => ⟨h.symm.notMem_of_mem_left hz,
    not_endsBeside_both P hl hγ h hx hz hb⟩, fun y => (endsBeside_iff_endsIn P hl hγ h hx y).1 hb⟩
  exact (h.union_eq.symm.subset hz.1 : z ∈ U ∪ V).resolve_left fun g => hz.2 (hU z g)

variable (hno : ∀ l, D.IsHSeg l univ → ¬ Separates γ (range l))
include hno

/-- An outer side is not empty. -/
theorem outer_nonempty (P : D.IsIrreducible) (hl : D.IsHSeg l univ) (hγ : ¬ IsOfFinOrder γ) :
    (outer γ (range l)).Nonempty :=
  let ⟨_, h, _⟩ := exists_outer P hl hγ (hno l hl)
  closure_nonempty_iff.1 (h.nonempty.mono h.subset_closure_right)

/-- **A leaf on an outer side has a smaller one.** -/
theorem outer_subset_of_mem (P : D.IsIrreducible) (hl : D.IsHSeg l univ)
    (hl' : D.IsHSeg l' univ) (hγ : ¬ IsOfFinOrder γ) {x : X} (hx : x ∈ range l')
    (hxo : x ∈ outer γ (range l)) : outer γ (range l') ⊆ outer γ (range l) := by
  obtain ⟨I, h, he⟩ := exists_outer P hl hγ (hno l hl)
  obtain ⟨I', h', he'⟩ := exists_outer P hl' hγ (hno l' hl')
  have hd : Disjoint (range l') (range l) := Set.disjoint_left.2 fun z hz hz' =>
    hxo.1 (hl.range_eq hl' ⟨z, hz', hz⟩ ▸ hx)
  have hsub : range l' ⊆ outer γ (range l) :=
    h.symm.subset_of_mem (isPreconnected_range hl'.continuous) hd hx hxo
  rcases h'.subset_or_subset (isPreconnected_range hl.continuous) hd.symm with g | g
  · exact subset_union_left.trans (h.symm.subset_of_subset h' hsub g).2
  · exact absurd (h'.disjoint.symm.mono_left
      (subset_union_left.trans (h.symm.subset_of_subset h'.symm hsub g).1))
      ((he (l 0)).1.not_disjoint (he' (l 0)).1)

/-- Outer sides are nested or disjoint. -/
theorem outer_nested (P : D.IsIrreducible) (hl : D.IsHSeg l univ) (hl' : D.IsHSeg l' univ)
    (hγ : ¬ IsOfFinOrder γ) (hne : (outer γ (range l) ∩ outer γ (range l')).Nonempty) :
    outer γ (range l) ⊆ outer γ (range l') ∨ outer γ (range l') ⊆ outer γ (range l) := by
  obtain ⟨I, h, he⟩ := exists_outer P hl hγ (hno l hl)
  obtain ⟨I', h', he'⟩ := exists_outer P hl' hγ (hno l' hl')
  by_cases heq : (range l ∩ range l').Nonempty
  · exact Or.inl (hl.range_eq hl' heq ▸ Subset.rfl)
  rcases (h.outer_cases h' (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 heq))
    (he (l 0)).1 (he' (l 0)).1).1 with g | g | g
  exacts [Or.inl g, Or.inr g, absurd g (not_disjoint_iff_nonempty_inter.2 hne)]

/-- Being joined is transitive. -/
theorem Joined.trans (P : D.IsIrreducible) (hl' : D.IsHSeg l' univ) (hγ : ¬ IsOfFinOrder γ)
    (h : D.Joined γ l l') (h' : D.Joined γ l' l'') : D.Joined γ l l'' := by
  obtain ⟨M, hM, hMs⟩ := h
  obtain ⟨N, hN, hNs⟩ := h'
  obtain ⟨z, hz⟩ := outer_nonempty hno P hl' hγ
  rcases outer_nested hno P hM hN hγ ⟨z, hMs (Or.inr hz), hNs (Or.inl hz)⟩ with g | g
  · exact ⟨N, hN, union_subset ((subset_union_left.trans hMs).trans g)
      (subset_union_right.trans hNs)⟩
  · exact ⟨M, hM, union_subset (subset_union_left.trans hMs)
      ((subset_union_right.trans hNs).trans g)⟩

/-- **No leaf is joined to its translate.** -/
theorem not_joined_smul (P : D.IsIrreducible) (hl : D.IsHSeg l univ) (hγ : ¬ IsOfFinOrder γ) :
    ¬ D.Joined γ l (fun t => γ • l t) := by
  rintro ⟨M, hM, hsub⟩
  obtain ⟨I, h, he⟩ := exists_outer P hM hγ (hno M hM)
  obtain ⟨x, hx⟩ := outer_nonempty hno P hl hγ
  have hd : Disjoint ((γ • ·) '' range M) (range M) := by
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty, ← range_comp]
    intro hne
    exact (P.noInvariantLeaf M hM).2 γ (fun e => hγ (e ▸ IsOfFinOrder.one))
      ((range_comp _ _).symm.trans ((hM.smul γ).range_eq hM hne))
  refine Set.disjoint_left.1 (h.disjoint_image_outer hd (fun z => (he z).1) fun z => (he z).2).2.2
    ⟨x, hsub (Or.inl hx), rfl⟩ (hsub (Or.inr ?_))
  rw [show range (fun t => γ • l t) = (γ • ·) '' range l from range_comp _ _]
  exact image_outer_subset _ ⟨x, hx, rfl⟩

end Surface.FlatCover
