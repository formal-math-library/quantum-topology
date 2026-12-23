/-
The ends on the right edge of a tangle of the bigon: their order, and how they correspond when
two tangles have the same states or differ by two ends.
-/
import Canon.Lemmas.Skein.BigonRightWord
import Canon.Lemmas.Skein.EndGaugeBoundary
import Canon.Lemmas.Skein.StripGluing

/-!
# The ends on the right edge of a tangle of the bigon

The list `Skein.Bigon.rightEnds a` of the ends on the right edge of a tangle of the bigon is the
only list of these ends in which the heights increase strictly.  So it can be computed from any
correspondence of the ends of two tangles that keeps the end segments: if the states of two
tangles agree, the two have the same word on the right edge and the same relabelled states,
whatever their bands are; and if the states of the second are those of the first and two more
consecutive ends on the right edge, the list of the second is that of the first with the two new
ends inserted at one place.

## Main statements

* `Skein.Bigon.mem_rightEnds`, `Skein.Bigon.pairwise_rightEnds`, `Skein.Bigon.eq_rightEnds`: the
  list of the ends on the right edge is the strictly increasing list of these ends.
* `Skein.Bigon.rightEnds_eq_map`, `Skein.Bigon.exists_rightEnds_eq_insert`: the list of a tangle
  whose ends are those of another tangle, and those of another tangle with two more ends.
* `Skein.Bigon.relabelRight_rightWord`, `Skein.Bigon.relabelRight_map`,
  `Skein.Bigon.relabelRight_insert`: the relabelled states, for the word itself, under a
  correspondence of the ends, and with two more ends.
* `Skein.Bigon.rightWord_eq_of_bandEnds_eq`, `Skein.Bigon.bandEnds_relabelRight_eq_of_bandEnds_eq`:
  the word on the right edge and the relabelled states depend only on the states.
* `Skein.Bigon.isRightRelabel_iff`: the relation `Skein.Bigon.IsRightRelabel` can be read in any
  parametrisation of the tangle.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-! ### Lists -/

section Lists

variable {α β γ : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]

/-- The position of the image of an element in the image of a list under an injective map. -/
theorem idxOf_map_of_injective {g : α → β} (hg : Function.Injective g) (x : α) (l : List α) :
    (l.map g).idxOf (g x) = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ih]
    by_cases h : y = x
    · subst h
      simp
    · have h' : (g y == g x) = false := by simpa using fun e => h (hg e)
      have h'' : (y == x) = false := by simpa using h
      rw [h', h'']

/-- **Two letters inserted at one place.**  Let the list `l'` be the image of the list `l` under
an injective map `g` with two more elements `v`, `u` inserted at the place `k`, and let the word
`s'` be the word `s` with two letters `b'`, `b` inserted at the place `k`.  Then the letter of
`s'` at the position of `g x` in `l'` is the letter of `s` at the position of `x` in `l`, and
the letters of `s'` at the positions of `v` and `u` are `b'` and `b`. -/
theorem getD_idxOf_insert {g : α → β} (hg : Function.Injective g) {v u : β}
    (hv : ∀ x, g x ≠ v) (hu : ∀ x, g x ≠ u) (hvu : v ≠ u) (d b b' : γ) (k : ℕ) (l : List α)
    (s : List γ) (hk : k ≤ l.length) (hs : k ≤ s.length) :
    (∀ x, (s.take k ++ b' :: b :: s.drop k).getD
        (((l.take k).map g ++ v :: u :: (l.drop k).map g).idxOf (g x)) d =
        s.getD (l.idxOf x) d) ∧
      (s.take k ++ b' :: b :: s.drop k).getD
        (((l.take k).map g ++ v :: u :: (l.drop k).map g).idxOf v) d = b' ∧
      (s.take k ++ b' :: b :: s.drop k).getD
        (((l.take k).map g ++ v :: u :: (l.drop k).map g).idxOf u) d = b := by
  induction k generalizing l s with
  | zero =>
    simp only [List.take_zero, List.map_nil, List.nil_append, List.drop_zero]
    refine ⟨fun x => ?_, ?_, ?_⟩
    · rw [List.idxOf_cons, List.idxOf_cons, idxOf_map_of_injective hg]
      have h1 : (v == g x) = false := by simpa using (hv x).symm
      have h2 : (u == g x) = false := by simpa using (hu x).symm
      simp [h1, h2]
    · simp
    · rw [List.idxOf_cons, List.idxOf_cons]
      have h1 : (v == u) = false := by simpa using hvu
      simp [h1]
  | succ k ih =>
    obtain _ | ⟨y, l⟩ := l
    · simp at hk
    obtain _ | ⟨z, s⟩ := s
    · simp at hs
    obtain ⟨h1, h2, h3⟩ := ih l s (by simpa using hk) (by simpa using hs)
    simp only [List.take_succ_cons, List.map_cons, List.cons_append, List.drop_succ_cons]
    refine ⟨fun x => ?_, ?_, ?_⟩
    · rw [List.idxOf_cons, List.idxOf_cons]
      by_cases h : y = x
      · subst h
        simp
      · have h' : (g y == g x) = false := by simpa using fun e => h (hg e)
        have h'' : (y == x) = false := by simpa using h
        simp only [h', h'', cond_false, List.getD_cons_succ]
        exact h1 x
    · rw [List.idxOf_cons]
      have h' : (g y == v) = false := by simpa using hv y
      simp only [h', cond_false, List.getD_cons_succ]
      exact h2
    · rw [List.idxOf_cons]
      have h' : (g y == u) = false := by simpa using hu y
      simp only [h', cond_false, List.getD_cons_succ]
      exact h3

end Lists

/-! ### The heights of the ends over one component of the end locus -/

section Param

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- Two points on two different ends of a boundary tangle that lie over one connected component
of the end locus have different heights. -/
theorem IsTangleParam.snd_ne_snd_of_connectedComponentIn_eq (h : IsTangleParam I X c a)
    {e e' : Fin m × Bool} (hne : e ≠ e')
    (hcc : connectedComponentIn X (a e.1 (endParam e.2, 0)).1 =
      connectedComponentIn X (a e'.1 (endParam e'.2, 0)).1)
    {p p' : S × ℝ} (hp : p ∈ endSegment a e) (hp' : p' ∈ endSegment a e') : p.2 ≠ p'.2 := by
  intro heq
  have hb := h.endSegment_subset e hp
  have hb' := h.endSegment_subset e' hp'
  have hpp : p = p' := h.2.2.2 p hb.1 p' hb'.1 hb.2 hb'.2
    (by rw [h.fst_eq_of_mem_endSegment hp, h.fst_eq_of_mem_endSegment hp', hcc]) heq
  exact hne (h.eq_of_mem_endSegment hp (hpp ▸ hp'))

/-- The heights of the points of two different ends of a boundary tangle over one connected
component of the end locus are in the order of the heights of the middle points of the two
ends. -/
theorem IsTangleParam.snd_lt_snd_iff_of_connectedComponentIn_eq (h : IsTangleParam I X c a)
    {e e' : Fin m × Bool} (hne : e ≠ e')
    (hcc : connectedComponentIn X (a e.1 (endParam e.2, 0)).1 =
      connectedComponentIn X (a e'.1 (endParam e'.2, 0)).1)
    {p p' : S × ℝ} (hp : p ∈ endSegment a e) (hp' : p' ∈ endSegment a e') :
    p.2 < p'.2 ↔ endHeight a e < endHeight a e' := by
  have hQ : IsPreconnected (endSegment a e ×ˢ endSegment a e') :=
    (h.isPreconnected_endSegment e).prod (h.isPreconnected_endSegment e')
  have hf : Continuous fun q : (S × ℝ) × (S × ℝ) => q.2.2 - q.1.2 := by fun_prop
  have hord := (hQ.image _ hf.continuousOn).ordConnected
  have key : ∀ q₁ ∈ endSegment a e ×ˢ endSegment a e',
      ∀ q₂ ∈ endSegment a e ×ˢ endSegment a e', 0 < q₁.2.2 - q₁.1.2 → 0 < q₂.2.2 - q₂.1.2 := by
    intro q₁ hq₁ q₂ hq₂ h1
    by_contra h2
    rw [not_lt] at h2
    obtain ⟨q, hq, hq0⟩ : (0 : ℝ) ∈ (fun q : (S × ℝ) × (S × ℝ) => q.2.2 - q.1.2) ''
        (endSegment a e ×ˢ endSegment a e') :=
      hord.out (mem_image_of_mem _ hq₂) (mem_image_of_mem _ hq₁) ⟨h2, h1.le⟩
    exact h.snd_ne_snd_of_connectedComponentIn_eq hne hcc hq.1 hq.2 (sub_eq_zero.1 hq0).symm
  have hm : ((a e.1 (endParam e.2, 0), a e'.1 (endParam e'.2, 0)) : (S × ℝ) × (S × ℝ)) ∈
      endSegment a e ×ˢ endSegment a e' := ⟨endMid_mem a e, endMid_mem a e'⟩
  have hq : ((p, p') : (S × ℝ) × (S × ℝ)) ∈ endSegment a e ×ˢ endSegment a e' := ⟨hp, hp'⟩
  exact ⟨fun hlt => sub_pos.1 (key _ hq _ hm (sub_pos.2 hlt)),
    fun hlt => sub_pos.1 (key _ hm _ hq (sub_pos.2 hlt))⟩

end Param

/-! ### States carried by a correspondence of the ends -/

section States

variable {M L : Type*} {m m' : ℕ} {a : Fin m → ℝ × ℝ → M} {a' : Fin m' → ℝ × ℝ → M}

/-- A bijection of the ends of two systems of rectangles that keeps the end segments and the
labels carries the ends with a given label to the ends with this label. -/
theorem bandEnds_eq_of_equiv (g : Fin m × Bool ≃ Fin m' × Bool)
    (hg : ∀ e, endSegment a' (g e) = endSegment a e) {τ : Fin m → Bool → L}
    {τ' : Fin m' → Bool → L} (hτ : ∀ e, τ' (g e).1 (g e).2 = τ e.1 e.2) :
    bandEnds a' τ' = bandEnds a τ := by
  funext l
  ext p
  rw [mem_bandEnds_iff, mem_bandEnds_iff]
  constructor
  · rintro ⟨e', hl, hp⟩
    obtain ⟨e, rfl⟩ := g.surjective e'
    exact ⟨e, (hτ e).symm.trans hl, (hg e ▸ hp : p ∈ endSegment a e)⟩
  · rintro ⟨e, hl, hp⟩
    exact ⟨g e, (hτ e).trans hl, ((hg e).symm ▸ hp : p ∈ endSegment a' (g e))⟩

/-- A bijection of the ends of a system of rectangles with two ends `U`, `V` and the ends of
another system, which keeps the end segments and the labels, carries the ends with a given
label to the ends of the other system with this label and those of `U`, `V` that carry it. -/
theorem bandEnds_eq_addEnds_of_equiv (g : Fin (m + 1) × Bool ≃ Fin m' × Bool) {U V : Set M}
    (hU : endSegment a' (g (0, false)) = U) (hV : endSegment a' (g (0, true)) = V)
    (hg : ∀ k b, endSegment a' (g (k.succ, b)) = endSegment a (k, b)) {τ : Fin m → Bool → L}
    {τ' : Fin m' → Bool → L} {x y : L} (hx : τ' (g (0, false)).1 (g (0, false)).2 = x)
    (hy : τ' (g (0, true)).1 (g (0, true)).2 = y)
    (hτ : ∀ k b, τ' (g (k.succ, b)).1 (g (k.succ, b)).2 = τ k b) :
    bandEnds a' τ' = addEnds (bandEnds a τ) U V x y := by
  funext l
  ext p
  rw [mem_bandEnds_iff]
  constructor
  · rintro ⟨e', hl, hp⟩
    obtain ⟨⟨i, b⟩, rfl⟩ := g.surjective e'
    induction i using Fin.cases with
    | zero =>
      cases b
      · exact Or.inl (Or.inr ⟨(hU ▸ hp : p ∈ U), hx.symm.trans hl⟩)
      · exact Or.inr ⟨(hV ▸ hp : p ∈ V), hy.symm.trans hl⟩
    | succ k =>
      exact Or.inl (Or.inl (mem_bandEnds_iff.2
        ⟨(k, b), (hτ k b).symm.trans hl, (hg k b ▸ hp : p ∈ endSegment a (k, b))⟩))
  · rintro ((hp | ⟨hp, rfl⟩) | ⟨hp, rfl⟩)
    · obtain ⟨e, hl, hp⟩ := mem_bandEnds_iff.1 hp
      exact ⟨g (e.1.succ, e.2), (hτ e.1 e.2).trans hl,
        ((hg e.1 e.2).symm ▸ hp : p ∈ endSegment a' (g (e.1.succ, e.2)))⟩
    · exact ⟨g (0, false), hx, (hU.symm ▸ hp : p ∈ endSegment a' (g (0, false)))⟩
    · exact ⟨g (0, true), hy, (hV.symm ▸ hp : p ∈ endSegment a' (g (0, true)))⟩

end States

/-! ### Tangles with the same states -/

section SameStates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [T2Space S]
  {X : Set S} {L : Type*} {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
  {a : Fin m → ℝ × ℝ → S × ℝ} {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

/-- **Tangles with the same states have the same ends.**  If two labelled boundary tangles have
the same ends with the same labels, there is a bijection of the ends of their rectangles that
keeps the end segments and the labels. -/
theorem IsTangleParam.exists_equiv_of_bandEnds_eq (h : IsTangleParam I X c a)
    (h' : IsTangleParam I X c' a') {σ : Fin m → Bool → L} {σ' : Fin m' → Bool → L}
    (hσ : bandEnds a σ = bandEnds a' σ') :
    ∃ g : Fin m × Bool ≃ Fin m' × Bool, (∀ e, endSegment a' (g e) = endSegment a e) ∧
      ∀ e, σ' (g e).1 (g e).2 = σ e.1 e.2 := by
  have hE : bandSystemSet c a ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) =
      bandSystemSet c' a' ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
    rw [← h.setOf_exists_mem_bandEnds σ, ← h'.setOf_exists_mem_bandEnds σ', hσ]
  obtain ⟨g, hg⟩ := h.exists_endEquiv h' hE
  exact ⟨g, fun e => (hg e).symm, fun e => (h'.label_eq_of_endSegment_eq hσ (hg e)).symm⟩

end SameStates

namespace Bigon

variable {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {c' : Fin n' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a' : Fin m' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-! ### The list of the ends on the right edge -/

/-- The end `e` of the arcs `a` lies on the right edge `x = 1` of the bigon. -/
def IsRightEnd (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (e : Fin m × Bool) : Prop :=
  ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = 1

/-- The list of the ends on the right edge consists of the ends on the right edge. -/
theorem mem_rightEnds {e : Fin m × Bool} : e ∈ rightEnds a ↔ IsRightEnd a e := by
  obtain ⟨j, b⟩ := e
  unfold rightEnds
  rw [List.mem_mergeSort, List.mem_filter, List.mem_product, decide_eq_true_eq]
  have hb : b ∈ [false, true] := by cases b <;> simp
  exact ⟨fun h => h.2, fun h => ⟨⟨List.mem_finRange j, hb⟩, h⟩⟩

/-- The list of the ends on the right edge has no repetition. -/
theorem nodup_rightEnds : (rightEnds a).Nodup := by
  unfold rightEnds
  refine (List.mergeSort_perm _ _).nodup_iff.2 (List.Nodup.filter _ ?_)
  exact (List.nodup_finRange m).product (by decide)

/-- The points under two ends on the right edge lie in one component of the boundary. -/
theorem IsRightEnd.connectedComponentIn_eq {e : Fin m × Bool} {e' : Fin m' × Bool}
    (he : IsRightEnd a e) (he' : IsRightEnd a' e') :
    connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
        (a e.1 (endParam e.2, 0)).1 =
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
        (a' e'.1 (endParam e'.2, 0)).1 := by
  rw [connectedComponentIn_boundary_strip ((mem_boundary_strip_iff _).2 (Or.inr he)),
    connectedComponentIn_boundary_strip ((mem_boundary_strip_iff _).2 (Or.inr he')),
    show ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = 1 from he,
    show ((a' e'.1 (endParam e'.2, 0)).1.1 : ℝ) = 1 from he']

/-- **The heights increase strictly along the list of the ends on the right edge.** -/
theorem pairwise_rightEnds (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) :
    (rightEnds a).Pairwise fun e e' => endHeight a e < endHeight a e' := by
  have hle : (rightEnds a).Pairwise fun e e' => endHeight a e ≤ endHeight a e' := by
    unfold rightEnds
    refine (List.pairwise_mergeSort ?_ ?_ _).imp ?_
    · intro x y z hxy hyz
      simp only [decide_eq_true_eq] at hxy hyz ⊢
      exact hxy.trans hyz
    · intro x y
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _
    · intro x y hxy
      exact of_decide_eq_true hxy
  refine (hle.and nodup_rightEnds).imp_of_mem ?_
  rintro e e' he he' ⟨hle, hne⟩
  exact lt_of_le_of_ne hle (h.snd_ne_snd_of_connectedComponentIn_eq hne
    ((mem_rightEnds.1 he).connectedComponentIn_eq (mem_rightEnds.1 he')) (endMid_mem a e)
    (endMid_mem a e'))

/-- **The list of the ends on the right edge is determined by its two properties**: a list of
the ends on the right edge along which the heights increase strictly is this list. -/
theorem eq_rightEnds (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) {l : List (Fin m × Bool)}
    (hmem : ∀ e, e ∈ l ↔ IsRightEnd a e)
    (hl : l.Pairwise fun e e' => endHeight a e < endHeight a e') : l = rightEnds a := by
  have : Std.Irrefl fun e e' : Fin m × Bool => endHeight a e < endHeight a e' :=
    ⟨fun _ => lt_irrefl _⟩
  have : Std.Antisymm fun e e' : Fin m × Bool => endHeight a e < endHeight a e' :=
    ⟨fun _ _ h1 h2 => absurd h2 (lt_asymm h1)⟩
  exact hl.eq_of_mem_iff (pairwise_rightEnds h) fun e => (hmem e).trans mem_rightEnds.symm

/-! ### Ends with the same end segments -/

/-- Two ends with the same end segment lie on the right edge together. -/
theorem isRightEnd_iff_of_endSegment_eq (h' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a')
    {e : Fin m × Bool} {e' : Fin m' × Bool} (he : endSegment a' e' = endSegment a e) :
    IsRightEnd a' e' ↔ IsRightEnd a e := by
  unfold IsRightEnd
  rw [← h'.fst_eq_of_mem_endSegment (he ▸ endMid_mem a e)]

/-- The heights of the middle points of two ends on the right edge are in the same order for
two parametrisations with the same end segments. -/
theorem endHeight_lt_iff_of_endSegment_eq (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (h' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a')
    {e₁ e₂ : Fin m × Bool} {e₁' e₂' : Fin m' × Bool}
    (he₁ : endSegment a' e₁' = endSegment a e₁) (he₂ : endSegment a' e₂' = endSegment a e₂)
    (hr₁ : IsRightEnd a e₁) (hr₂ : IsRightEnd a e₂) :
    endHeight a' e₁' < endHeight a' e₂' ↔ endHeight a e₁ < endHeight a e₂ := by
  have hm₁ : a e₁.1 (endParam e₁.2, 0) ∈ endSegment a' e₁' := he₁ ▸ endMid_mem a e₁
  have hm₂ : a e₂.1 (endParam e₂.2, 0) ∈ endSegment a' e₂' := he₂ ▸ endMid_mem a e₂
  by_cases hee : e₁' = e₂'
  · subst hee
    obtain rfl : e₁ = e₂ :=
      h.eq_of_mem_endSegment (endMid_mem a e₁) ((he₁.symm.trans he₂) ▸ endMid_mem a e₁)
    simp
  · exact (h'.snd_lt_snd_iff_of_connectedComponentIn_eq hee
      (((isRightEnd_iff_of_endSegment_eq h' he₁).2 hr₁).connectedComponentIn_eq
        ((isRightEnd_iff_of_endSegment_eq h' he₂).2 hr₂)) hm₁ hm₂).symm

/-- **The ends on the right edge of a tangle with the ends of another tangle.**  If a map `g`
of the ends keeps the end segments and every end of the second tangle on the right edge is in
its range, then the list of the ends on the right edge of the second tangle is the image of the
list of the first. -/
theorem rightEnds_eq_map (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (h' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a') {g : Fin m × Bool → Fin m' × Bool}
    (hg : ∀ e, endSegment a' (g e) = endSegment a e)
    (hsurj : ∀ e', IsRightEnd a' e' → ∃ e, g e = e') : rightEnds a' = (rightEnds a).map g := by
  symm
  refine eq_rightEnds h' (fun e' => ?_) ?_
  · rw [List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact (isRightEnd_iff_of_endSegment_eq h' (hg e)).2 (mem_rightEnds.1 he)
    · intro he'
      obtain ⟨e, rfl⟩ := hsurj e' he'
      exact ⟨e, mem_rightEnds.2 ((isRightEnd_iff_of_endSegment_eq h' (hg e)).1 he'), rfl⟩
  · rw [List.pairwise_map]
    refine (pairwise_rightEnds h).imp_of_mem fun {e₁ e₂} h1 h2 hlt => ?_
    exact (endHeight_lt_iff_of_endSegment_eq h h' (hg e₁) (hg e₂) (mem_rightEnds.1 h1)
      (mem_rightEnds.1 h2)).2 hlt

/-- **The ends on the right edge of a tangle with two more ends.**  Let a map `g` of the ends
keep the end segments, and let the ends of the second tangle on the right edge be those in the
range of `g` and two more, `v` below `u`, with no end of the first tangle between them.  Then the
list of the ends on the right edge of the second tangle is the image of the list of the first
with `v`, `u` inserted at one place. -/
theorem exists_rightEnds_eq_insert (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (h' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a') {g : Fin m × Bool → Fin m' × Bool}
    (hg : ∀ e, endSegment a' (g e) = endSegment a e) {v u : Fin m' × Bool}
    (hv : IsRightEnd a' v) (hu : IsRightEnd a' u)
    (hcov : ∀ e', IsRightEnd a' e' → e' = v ∨ e' = u ∨ ∃ e, g e = e')
    (hvu : endHeight a' v < endHeight a' u)
    (hno : ∀ e, IsRightEnd a e →
      endHeight a' (g e) < endHeight a' v ∨ endHeight a' u < endHeight a' (g e)) :
    ∃ k ≤ (rightEnds a).length, rightEnds a' =
      ((rightEnds a).take k).map g ++ v :: u :: ((rightEnds a).drop k).map g := by
  classical
  have hlt : ∀ e₁ ∈ rightEnds a, ∀ e₂ ∈ rightEnds a,
      (endHeight a' (g e₁) < endHeight a' (g e₂) ↔ endHeight a e₁ < endHeight a e₂) :=
    fun e₁ h1 e₂ h2 => endHeight_lt_iff_of_endSegment_eq h h' (hg e₁) (hg e₂)
      (mem_rightEnds.1 h1) (mem_rightEnds.1 h2)
  obtain ⟨L₁, hL₁⟩ : ∃ L₁, L₁ = (rightEnds a).filter fun e =>
      decide (endHeight a' (g e) < endHeight a' v) := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L₂, L₂ = (rightEnds a).filter fun e =>
      !decide (endHeight a' (g e) < endHeight a' v) := ⟨_, rfl⟩
  have hm₁ : ∀ x ∈ L₁, x ∈ rightEnds a ∧ endHeight a' (g x) < endHeight a' v := by
    intro x hx
    rw [hL₁, List.mem_filter] at hx
    exact ⟨hx.1, of_decide_eq_true hx.2⟩
  have hm₂ : ∀ y ∈ L₂, y ∈ rightEnds a ∧ endHeight a' u < endHeight a' (g y) := by
    intro y hy
    rw [hL₂, List.mem_filter] at hy
    exact ⟨hy.1, (hno y (mem_rightEnds.1 hy.1)).resolve_left (by simpa using hy.2)⟩
  have hp₁ : L₁.Pairwise fun e e' => endHeight a e < endHeight a e' :=
    hL₁ ▸ (pairwise_rightEnds h).sublist List.filter_sublist
  have hp₂ : L₂.Pairwise fun e e' => endHeight a e < endHeight a e' :=
    hL₂ ▸ (pairwise_rightEnds h).sublist List.filter_sublist
  have hsplit : L₁ ++ L₂ = rightEnds a := by
    refine eq_rightEnds h (fun e => ?_) (List.pairwise_append.2 ⟨hp₁, hp₂, fun x hx y hy => ?_⟩)
    · rw [List.mem_append, hL₁, hL₂, List.mem_filter, List.mem_filter, ← mem_rightEnds]
      constructor
      · rintro (⟨h1, -⟩ | ⟨h1, -⟩) <;> exact h1
      · intro he
        by_cases hp : endHeight a' (g e) < endHeight a' v
        · exact Or.inl ⟨he, decide_eq_true hp⟩
        · exact Or.inr ⟨he, by simpa using hp⟩
    · exact (hlt x (hm₁ x hx).1 y (hm₂ y hy).1).1
        ((hm₁ x hx).2.trans (hvu.trans (hm₂ y hy).2))
  refine ⟨L₁.length, ?_, ?_⟩
  · rw [← hsplit, List.length_append]
    exact Nat.le_add_right _ _
  rw [← hsplit, List.take_left' rfl, List.drop_left' rfl]
  symm
  refine eq_rightEnds h' (fun e' => ?_) ?_
  · simp only [List.mem_append, List.mem_map, List.mem_cons]
    constructor
    · rintro (⟨e, he, rfl⟩ | rfl | rfl | ⟨e, he, rfl⟩)
      · exact (isRightEnd_iff_of_endSegment_eq h' (hg e)).2 (mem_rightEnds.1 (hm₁ e he).1)
      · exact hv
      · exact hu
      · exact (isRightEnd_iff_of_endSegment_eq h' (hg e)).2 (mem_rightEnds.1 (hm₂ e he).1)
    · intro he'
      rcases hcov e' he' with rfl | rfl | ⟨e, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · have he : e ∈ L₁ ++ L₂ :=
          hsplit ▸ mem_rightEnds.2 ((isRightEnd_iff_of_endSegment_eq h' (hg e)).1 he')
        rcases List.mem_append.1 he with he | he
        · exact Or.inl ⟨e, he, rfl⟩
        · exact Or.inr (Or.inr (Or.inr ⟨e, he, rfl⟩))
  · refine List.pairwise_append.2 ⟨List.pairwise_map.2 ?_, List.pairwise_cons.2
      ⟨?_, List.pairwise_cons.2 ⟨?_, List.pairwise_map.2 ?_⟩⟩, ?_⟩
    · exact hp₁.imp_of_mem fun {e₁ e₂} h1 h2 hl => (hlt e₁ (hm₁ e₁ h1).1 e₂ (hm₁ e₂ h2).1).2 hl
    · intro e' he'
      rcases List.mem_cons.1 he' with rfl | he'
      · exact hvu
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
        exact hvu.trans (hm₂ e he).2
    · intro e' he'
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
      exact (hm₂ e he).2
    · exact hp₂.imp_of_mem fun {e₁ e₂} h1 h2 hl => (hlt e₁ (hm₂ e₁ h1).1 e₂ (hm₂ e₂ h2).1).2 hl
    · intro x hx y hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      rcases List.mem_cons.1 hy with rfl | hy
      · exact (hm₁ e he).2
      rcases List.mem_cons.1 hy with rfl | hy
      · exact (hm₁ e he).2.trans hvu
      · obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.1 hy
        exact (hm₁ e he).2.trans (hvu.trans (hm₂ e₂ he₂).2)

/-! ### The relabelled states -/

/-- The relabelled state of an end on the right edge is the letter of the word at the position
of the end in the list of the ends on the right edge. -/
theorem relabelRight_of_isRightEnd (σ : Fin m → Bool → ℤˣ) (s : List ℤˣ) {e : Fin m × Bool}
    (he : IsRightEnd a e) : relabelRight a σ s e.1 e.2 = s.getD ((rightEnds a).idxOf e) 1 :=
  if_pos he

/-- The relabelled state of an end that is not on the right edge is its state. -/
theorem relabelRight_of_not_isRightEnd (σ : Fin m → Bool → ℤˣ) (s : List ℤˣ) {e : Fin m × Bool}
    (he : ¬ IsRightEnd a e) : relabelRight a σ s e.1 e.2 = σ e.1 e.2 :=
  if_neg he

/-- Relabelling by the word on the right edge itself changes no state. -/
theorem relabelRight_rightWord (σ : Fin m → Bool → ℤˣ) : relabelRight a σ (rightWord a σ) = σ := by
  funext j b
  by_cases he : IsRightEnd a (j, b)
  · have hlt := List.idxOf_lt_length_of_mem (mem_rightEnds.2 he)
    refine (relabelRight_of_isRightEnd σ _ he).trans ?_
    unfold rightWord
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
      List.getElem_idxOf hlt]
    rfl
  · exact relabelRight_of_not_isRightEnd σ _ he

/-- The relabelled states of a tangle with the ends of another tangle: if a map `g` of the ends
keeps the end segments and the states, and carries the list of the ends on the right edge of
the first tangle to that of the second, then it keeps the relabelled states. -/
theorem relabelRight_map (h' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a')
    {g : Fin m × Bool → Fin m' × Bool} (hg : ∀ e, endSegment a' (g e) = endSegment a e)
    (hinj : Function.Injective g) (hL : rightEnds a' = (rightEnds a).map g)
    {σ : Fin m → Bool → ℤˣ} {σ' : Fin m' → Bool → ℤˣ}
    (hσ : ∀ e, σ' (g e).1 (g e).2 = σ e.1 e.2) (s : List ℤˣ) (e : Fin m × Bool) :
    relabelRight a' σ' s (g e).1 (g e).2 = relabelRight a σ s e.1 e.2 := by
  have hr := isRightEnd_iff_of_endSegment_eq h' (hg e)
  by_cases he : IsRightEnd a e
  · rw [relabelRight_of_isRightEnd σ' s (hr.2 he), relabelRight_of_isRightEnd σ s he, hL,
      idxOf_map_of_injective hinj]
  · rw [relabelRight_of_not_isRightEnd σ' s (mt hr.1 he), relabelRight_of_not_isRightEnd σ s he,
      hσ]

/-- **The relabelled states of a tangle with two more ends on the right edge.**  Let a map `g`
of the ends keep the end segments and the states, and let the list of the ends on the right edge
of the second tangle be the image of the list of the first with two ends `v`, `u` inserted at
the place `k`.  Then relabelling the second tangle by the word `s` with two letters `b'`, `b`
inserted at the place `k` gives the relabelled states of the first tangle on the ends in the
range of `g`, the state `b'` on `v` and the state `b` on `u`. -/
theorem relabelRight_insert (h' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a')
    {g : Fin m × Bool → Fin m' × Bool} (hg : ∀ e, endSegment a' (g e) = endSegment a e)
    (hinj : Function.Injective g) {v u : Fin m' × Bool} (hv : ∀ e, g e ≠ v) (hu : ∀ e, g e ≠ u)
    (hvu : v ≠ u) {k : ℕ} (hk : k ≤ (rightEnds a).length)
    (hL : rightEnds a' = ((rightEnds a).take k).map g ++ v :: u :: ((rightEnds a).drop k).map g)
    {σ : Fin m → Bool → ℤˣ} {σ' : Fin m' → Bool → ℤˣ}
    (hσ : ∀ e, σ' (g e).1 (g e).2 = σ e.1 e.2) {s : List ℤˣ} (hs : k ≤ s.length) (b b' : ℤˣ) :
    (∀ e, relabelRight a' σ' (s.take k ++ b' :: b :: s.drop k) (g e).1 (g e).2 =
        relabelRight a σ s e.1 e.2) ∧
      relabelRight a' σ' (s.take k ++ b' :: b :: s.drop k) v.1 v.2 = b' ∧
      relabelRight a' σ' (s.take k ++ b' :: b :: s.drop k) u.1 u.2 = b := by
  obtain ⟨h1, h2, h3⟩ := getD_idxOf_insert hinj hv hu hvu (1 : ℤˣ) b b' k (rightEnds a) s hk hs
  have hmv : IsRightEnd a' v := mem_rightEnds.1 (by rw [hL]; simp)
  have hmu : IsRightEnd a' u := mem_rightEnds.1 (by rw [hL]; simp)
  refine ⟨fun e => ?_, ?_, ?_⟩
  · have hr := isRightEnd_iff_of_endSegment_eq h' (hg e)
    by_cases he : IsRightEnd a e
    · rw [relabelRight_of_isRightEnd σ' _ (hr.2 he), relabelRight_of_isRightEnd σ s he, hL]
      exact h1 e
    · rw [relabelRight_of_not_isRightEnd σ' _ (mt hr.1 he),
        relabelRight_of_not_isRightEnd σ s he, hσ]
  · rw [relabelRight_of_isRightEnd σ' _ hmv, hL]
    exact h2
  · rw [relabelRight_of_isRightEnd σ' _ hmu, hL]
    exact h3

/-! ### The word on the right edge and the relabelled states depend only on the states -/

/-- **The word on the right edge depends only on the states**, not on the bands nor on their
parametrisation. -/
theorem rightWord_eq_of_bandEnds_eq (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (h' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a')
    {σ : Fin m → Bool → ℤˣ} {σ' : Fin m' → Bool → ℤˣ}
    (hσ : bandEnds a σ = bandEnds a' σ') : rightWord a' σ' = rightWord a σ := by
  obtain ⟨g, hg, hτ⟩ := h.exists_equiv_of_bandEnds_eq h' hσ
  unfold rightWord
  rw [rightEnds_eq_map h h' hg fun e' _ => g.surjective e', List.map_map]
  exact List.map_congr_left fun e _ => hτ e

/-- **The relabelled states depend only on the states**, not on the bands nor on their
parametrisation. -/
theorem bandEnds_relabelRight_eq_of_bandEnds_eq (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (h' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a')
    {σ : Fin m → Bool → ℤˣ} {σ' : Fin m' → Bool → ℤˣ}
    (hσ : bandEnds a σ = bandEnds a' σ') (s : List ℤˣ) :
    bandEnds a' (relabelRight a' σ' s) = bandEnds a (relabelRight a σ s) := by
  obtain ⟨g, hg, hτ⟩ := h.exists_equiv_of_bandEnds_eq h' hσ
  exact bandEnds_eq_of_equiv g hg (relabelRight_map h' hg g.injective
    (rightEnds_eq_map h h' hg fun e' _ => g.surjective e') hτ s)

/-- **Relabelling in terms of any parametrisation.**  For every parametrisation of the stated
tangle `T` of the bigon, with the states `σ`: the tangle `T` has the word `μ` on the right edge
and `T'` is `T` with `μ` replaced by `s` exactly when `μ` is the word of `σ`, the word `s` has
the length of `μ` and `T'` consists of the same bands with the states `σ` relabelled by `s`. -/
theorem isRightRelabel_iff (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) {σ : Fin m → Bool → ℤˣ}
    {T T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (hT : T.1 = (bandSystemSet c a, bandEnds a σ)) {μ s : List ℤˣ} :
    IsRightRelabel T T' μ s ↔ μ = rightWord a σ ∧ s.length = μ.length ∧
      T'.1 = (bandSystemSet c a, bandEnds a (relabelRight a σ s)) := by
  constructor
  · rintro ⟨n₂, m₂, c₂, a₂, σ₂, h₂, hT₂, rfl, hs, hT'⟩
    have hB : bandSystemSet c₂ a₂ = bandSystemSet c a := congrArg Prod.fst (hT₂.symm.trans hT)
    have hσ : bandEnds a σ = bandEnds a₂ σ₂ := congrArg Prod.snd (hT.symm.trans hT₂)
    refine ⟨rightWord_eq_of_bandEnds_eq h h₂ hσ, hs, ?_⟩
    rw [hT', hB, bandEnds_relabelRight_eq_of_bandEnds_eq h h₂ hσ]
  · rintro ⟨rfl, hs, hT'⟩
    exact ⟨n, m, c, a, σ, h, hT, rfl, hs, hT'⟩

end Bigon

end Skein
