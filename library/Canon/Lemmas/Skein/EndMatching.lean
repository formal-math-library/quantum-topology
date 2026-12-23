/-
The weight of a stated tangle whose ends lie over a connected end locus: the weight of the
system of its arcs, with the heights and the labels of their ends.
-/
import Canon.Lemmas.Skein.EndWeight
import Canon.Lemmas.Skein.TangleComponents
import Canon.Lemmas.Skein.TangleStates

/-!
# The end weight of a stated tangle

Let the end locus `X` be connected, so that the ends of a boundary tangle have pairwise different
heights.  The components with ends of a stated tangle with labels `±1` form a system of arcs
whose ends are ordered by their heights and labelled.  The *end weight* of the tangle, in a
commutative ring `R` with a chosen element `c₀`, is the weight `Skein.EndWeight.weight` of this
system.  It does not depend on the parametrisation of the tangle.

## Main definitions and statements

* `Skein.endHeight a e`: the height of the middle point of an end.
* `Skein.IsTangleParam.weight_eq`: a comparison principle: a system of arcs whose ends
  correspond to the ends of a parametrised tangle, with the same order of heights, the same
  labels and the same arcs, all but at most one, has the weight of the tangle.
* `Skein.StatedTangle.endWeight c₀ T`, `Skein.StatedTangle.endWeight_eq`: the end weight and
  its value for any parametrisation.
* `Skein.StatedTangle.endWeight_eq_one`, `Skein.StatedTangle.endWeight_eq_of_subset`,
  `Skein.StatedTangle.IsotopicB.endWeight_eq`: a tangle without ends has the end weight `1`; the
  end weight depends only on the ends and on the components with ends, and is invariant under
  isotopy.
-/

open scoped Manifold
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [T2Space S]
  {X : Set S} {R : Type*} [CommRing R]

section Param

variable {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

/-- The height of an end of a rectangle: the height of its middle point. -/
def endHeight {M : Type*} {m : ℕ} (a : Fin m → ℝ × ℝ → M × ℝ) (e : Fin m × Bool) : ℝ :=
  (a e.1 (endParam e.2, 0)).2

omit [TopologicalSpace S] [ChartedSpace H S] [T2Space S] in
/-- The middle point of an end lies on the end. -/
theorem endMid_mem (a : Fin m → ℝ × ℝ → S × ℝ) (e : Fin m × Bool) :
    a e.1 (endParam e.2, 0) ∈ endSegment a e :=
  ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩

omit [T2Space S] in
/-- Two points on two different ends of a boundary tangle with connected end locus have
different heights. -/
theorem IsTangleParam.snd_ne_snd (h : IsTangleParam I X c a) (hX : IsPreconnected X)
    {e e' : Fin m × Bool} (hne : e ≠ e') {p p' : S × ℝ} (hp : p ∈ endSegment a e)
    (hp' : p' ∈ endSegment a e') : p.2 ≠ p'.2 := by
  intro heq
  have hb := h.endSegment_subset e hp
  have hb' := h.endSegment_subset e' hp'
  have hx : p.1 ∈ X := by
    rw [h.fst_eq_of_mem_endSegment hp]
    exact h.end_mem e
  have hx' : p'.1 ∈ X := by
    rw [h.fst_eq_of_mem_endSegment hp']
    exact h.end_mem e'
  have hcc : connectedComponentIn X p.1 = connectedComponentIn X p'.1 := by
    rw [hX.connectedComponentIn hx, hX.connectedComponentIn hx']
  have hpp : p = p' := h.2.2.2 p hb.1 p' hb'.1 hb.2 hb'.2 hcc heq
  exact hne (h.eq_of_mem_endSegment hp (hpp ▸ hp'))

omit [T2Space S] in
/-- The heights of the points of two different ends of a boundary tangle with connected end
locus are in the order of the heights of the middle points of the two ends. -/
theorem IsTangleParam.snd_lt_snd_iff (h : IsTangleParam I X c a) (hX : IsPreconnected X)
    {e e' : Fin m × Bool} (hne : e ≠ e') {p p' : S × ℝ} (hp : p ∈ endSegment a e)
    (hp' : p' ∈ endSegment a e') : p.2 < p'.2 ↔ endHeight a e < endHeight a e' := by
  have hQ : IsPreconnected (endSegment a e ×ˢ endSegment a e') :=
    (h.isPreconnected_endSegment e).prod (h.isPreconnected_endSegment e')
  have hf : Continuous fun q : (S × ℝ) × (S × ℝ) => q.2.2 - q.1.2 := by fun_prop
  have him := hQ.image _ hf.continuousOn
  have hord := him.ordConnected
  have key : ∀ q₁ ∈ endSegment a e ×ˢ endSegment a e',
      ∀ q₂ ∈ endSegment a e ×ˢ endSegment a e', 0 < q₁.2.2 - q₁.1.2 → 0 < q₂.2.2 - q₂.1.2 := by
    intro q₁ hq₁ q₂ hq₂ h1
    by_contra h2
    rw [not_lt] at h2
    have h0 : (0 : ℝ) ∈ (fun q : (S × ℝ) × (S × ℝ) => q.2.2 - q.1.2) ''
        (endSegment a e ×ˢ endSegment a e') :=
      hord.out (mem_image_of_mem _ hq₂) (mem_image_of_mem _ hq₁) ⟨h2, h1.le⟩
    obtain ⟨q, hq, hq0⟩ := h0
    exact h.snd_ne_snd hX hne hq.1 hq.2 (sub_eq_zero.1 hq0).symm
  have hm : ((a e.1 (endParam e.2, 0), a e'.1 (endParam e'.2, 0)) : (S × ℝ) × (S × ℝ)) ∈
      endSegment a e ×ˢ endSegment a e' := ⟨endMid_mem a e, endMid_mem a e'⟩
  have hq : ((p, p') : (S × ℝ) × (S × ℝ)) ∈ endSegment a e ×ˢ endSegment a e' := ⟨hp, hp'⟩
  constructor
  · intro hlt
    have := key _ hq _ hm (sub_pos.2 hlt)
    exact sub_pos.1 this
  · intro hlt
    have := key _ hm _ hq (sub_pos.2 hlt)
    exact sub_pos.1 this

omit [T2Space S] in
/-- **Comparison principle.**  Let a system of `m` arcs with heights `h` and labels `ε` be given
together with a bijection `g` from its ends to the ends of a boundary tangle with connected end
locus, such that the order of the heights of two ends is the order of the heights of the
corresponding ends of the tangle, corresponding ends have the same label, and the two ends of
every arc of the system, but at most one arc, go to the two ends of one rectangle of the tangle.
Then the system has the weight of the arcs of the tangle. -/
theorem IsTangleParam.weight_eq (c₀ : R) (h' : IsTangleParam I X c' a') (hX : IsPreconnected X)
    (σ' : Fin m' → Bool → ℤˣ) (h : Fin m × Bool → ℝ) (ε : Fin m × Bool → ℤˣ)
    (g : Fin m × Bool ≃ Fin m' × Bool)
    (hh : ∀ e e', e ≠ e' → ∃ p ∈ endSegment a' (g e), ∃ p' ∈ endSegment a' (g e'),
      (h e < h e' ↔ p.2 < p'.2))
    (hε : ∀ e, ε e = σ' (g e).1 (g e).2)
    (hg : ∀ i j : Fin m, i ≠ j → (g (i, false)).1 = (g (i, true)).1 ∨
      (g (j, false)).1 = (g (j, true)).1) :
    EndWeight.weight c₀ m h ε =
      EndWeight.weight c₀ m' (endHeight a') (fun e => σ' e.1 e.2) := by
  rw [← EndWeight.weight_comp_equiv c₀ (endHeight a') (fun e => σ' e.1 e.2) g hg]
  have hεeq : ε = (fun e : Fin m' × Bool => σ' e.1 e.2) ∘ g := funext hε
  rw [hεeq]
  refine EndWeight.weight_congr_order c₀ _ fun e e' => ?_
  by_cases hee : e = e'
  · subst hee
    simp
  · obtain ⟨p, hp, p', hp', hiff⟩ := hh e e' hee
    rw [hiff]
    exact h'.snd_lt_snd_iff hX (fun hgg => hee (g.injective hgg)) hp hp'

omit [T2Space S] in
/-- The ends of the rectangles of a boundary tangle cover its boundary points. -/
theorem IsTangleParam.iUnion_endSegment (h : IsTangleParam I X c a) :
    ⋃ e, endSegment a e = bandSystemSet c a ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
  refine Subset.antisymm (iUnion_subset fun e => h.endSegment_subset e) ?_
  rintro p ⟨hp, hb⟩
  exact mem_iUnion.2 (h.exists_mem_endSegment hp hb)

/-- The ends of two boundary tangles with the same boundary points correspond to each other. -/
theorem IsTangleParam.exists_endEquiv (h : IsTangleParam I X c a) (h' : IsTangleParam I X c' a')
    (hE : bandSystemSet c a ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) =
      bandSystemSet c' a' ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) :
    ∃ g : Fin m × Bool ≃ Fin m' × Bool, ∀ e, endSegment a e = endSegment a' (g e) := by
  refine FinitePieces.exists_equiv
    (fun e => ⟨⟨_, endMid_mem a e⟩, h.isPreconnected_endSegment e⟩)
    (fun e => (h.isCompact_endSegment e).isClosed) ?_
    (fun e => ⟨⟨_, endMid_mem a' e⟩, h'.isPreconnected_endSegment e⟩)
    (fun e => (h'.isCompact_endSegment e).isClosed) ?_ ?_
  · intro e e' hne
    rw [Function.onFun, Set.disjoint_left]
    exact fun p hp hp' => hne (h.eq_of_mem_endSegment hp hp')
  · intro e e' hne
    rw [Function.onFun, Set.disjoint_left]
    exact fun p hp hp' => hne (h'.eq_of_mem_endSegment hp hp')
  · rw [h.iUnion_endSegment, h'.iUnion_endSegment, hE]

omit [T2Space S] in
/-- The boundary points of a boundary tangle are the points of its ends, whatever their
labels. -/
theorem IsTangleParam.setOf_exists_mem_bandEnds {L : Type*} (h : IsTangleParam I X c a)
    (σ : Fin m → Bool → L) :
    {p | ∃ l, p ∈ bandEnds a σ l} =
      bandSystemSet c a ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
  rw [← h.iUnion_endSegment]
  ext p
  simp only [mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨l, hp⟩
    obtain ⟨e, -, s, hs, rfl⟩ := mem_bandEnds_iff.1 hp
    exact ⟨e, s, hs, rfl⟩
  · rintro ⟨e, s, hs, rfl⟩
    exact ⟨σ e.1 e.2, mem_bandEnds_iff.2 ⟨e, rfl, s, hs, rfl⟩⟩

omit [T2Space S] in
/-- If two labelled boundary tangles have the same ends with the same labels, then two equal
ends of their rectangles have the same label. -/
theorem IsTangleParam.label_eq_of_endSegment_eq {L : Type*} (h' : IsTangleParam I X c' a')
    {σ : Fin m → Bool → L} {σ' : Fin m' → Bool → L} (hσ : bandEnds a σ = bandEnds a' σ')
    {e : Fin m × Bool} {e' : Fin m' × Bool} (hseg : endSegment a e = endSegment a' e') :
    σ e.1 e.2 = σ' e'.1 e'.2 := by
  have hmem : a e.1 (endParam e.2, 0) ∈ bandEnds a σ (σ e.1 e.2) :=
    mem_bandEnds_iff.2 ⟨e, rfl, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  rw [hσ] at hmem
  obtain ⟨e'', hl, s, hs, hp⟩ := mem_bandEnds_iff.1 hmem
  have h1 : a e.1 (endParam e.2, 0) ∈ endSegment a' e'' := ⟨s, hs, hp⟩
  have h2 : a e.1 (endParam e.2, 0) ∈ endSegment a' e' := hseg ▸ endMid_mem a e
  rw [← h'.eq_of_mem_endSegment h1 h2]
  exact hl.symm

/-- **Tangles with the same ends and the same arcs have the same weight.**  If two labelled
boundary tangles with connected end locus have the same ends with the same labels, and every
rectangle of the first, but at most one, is contained in the second, then the systems of their
arcs have the same weight. -/
theorem IsTangleParam.weight_eq_of_subset (c₀ : R) (h : IsTangleParam I X c a)
    (h' : IsTangleParam I X c' a') (hX : IsPreconnected X) {σ : Fin m → Bool → ℤˣ}
    {σ' : Fin m' → Bool → ℤˣ} (hσ : bandEnds a σ = bandEnds a' σ')
    (hsub : ∃ j₁ : Option (Fin m), ∀ j : Fin m, some j ≠ j₁ →
      a j '' bandRect ⊆ bandSystemSet c' a') :
    EndWeight.weight c₀ m (endHeight a) (fun e => σ e.1 e.2) =
      EndWeight.weight c₀ m' (endHeight a') (fun e => σ' e.1 e.2) := by
  have hE : bandSystemSet c a ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) =
      bandSystemSet c' a' ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
    rw [← h.setOf_exists_mem_bandEnds σ, ← h'.setOf_exists_mem_bandEnds σ', hσ]
  obtain ⟨g, hg⟩ := h.exists_endEquiv h' hE
  obtain ⟨j₁, hj₁⟩ := hsub
  have hmid : ∀ e, a e.1 (endParam e.2, 0) ∈ endSegment a' (g e) := fun e =>
    hg e ▸ endMid_mem a e
  refine h'.weight_eq c₀ hX σ' (endHeight a) (fun e => σ e.1 e.2) g
    (fun e e' _ => ⟨_, hmid e, _, hmid e', Iff.rfl⟩)
    (fun e => h'.label_eq_of_endSegment_eq hσ (hg e)) fun i j hij => ?_
  have key : ∀ k : Fin m, some k ≠ j₁ → (g (k, false)).1 = (g (k, true)).1 := by
    intro k hk
    have hJ : Joined (bandSystemSet c' a') (a k (endParam false, 0)) (a k (endParam true, 0)) :=
      Joined.of_isPreconnected (h.isPreconnected_strip k le_rfl le_rfl) (hj₁ k hk)
        ⟨_, endParam_mem_bandRect false ⟨by norm_num, by norm_num⟩, rfl⟩
        ⟨_, endParam_mem_bandRect true ⟨by norm_num, by norm_num⟩, rfl⟩
    exact (h'.joined_endSegment_iff (hmid (k, false)) (hmid (k, true))).1 hJ
  by_cases hi : some i = j₁
  · refine Or.inr (key j fun hj => hij ?_)
    exact Option.some_injective _ (hi.trans hj.symm)
  · exact Or.inl (key i hi)

end Param

/-! ### The end weight of a stated tangle -/

/-- The *end weight* of a stated tangle with labels `±1`, in a commutative ring `R` with a
chosen element `c₀`: the weight of the system of its components with ends, with the heights
and the labels of their ends.  For a tangle with `m` such components it is
`c₀ ^ m * ∏ (ε₀ - ε₁) * s`, the product over the components of the differences of the labels
of their two ends, times the sign `s` of the order of the heights of all ends, listed component
by component.  It is meant for a connected end locus, where it does not depend on the
parametrisation chosen here (`Skein.StatedTangle.endWeight_eq`). -/
def StatedTangle.endWeight (c₀ : R) (T : StatedTangle I X ℤˣ) : R :=
  EndWeight.weight c₀ T.2.choose_spec.choose
    (endHeight T.2.choose_spec.choose_spec.choose_spec.choose)
    (fun e => T.2.choose_spec.choose_spec.choose_spec.choose_spec.choose e.1 e.2)

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **The end weight does not depend on the parametrisation**: for every parametrisation of a
stated tangle with connected end locus, it is the weight of the system of the rectangles. -/
theorem StatedTangle.endWeight_eq (c₀ : R) (hX : IsPreconnected X) (T : StatedTangle I X ℤˣ)
    (h : IsTangleParam I X c a) (hB : T.1.1 = bandSystemSet c a) {σ : Fin m → Bool → ℤˣ}
    (he : T.1.2 = bandEnds a σ) :
    T.endWeight c₀ = EndWeight.weight c₀ m (endHeight a) (fun e => σ e.1 e.2) := by
  obtain ⟨h₀, hB₀, he₀⟩ := T.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  refine h₀.weight_eq_of_subset c₀ h hX (he₀.symm.trans he) ⟨none, fun j _ y hy => ?_⟩
  have h1 : y ∈ T.1.1 := (Set.ext_iff.1 hB₀ y).2 (Or.inr (mem_iUnion.2 ⟨j, hy⟩))
  exact (Set.ext_iff.1 hB y).1 h1

/-- **A stated tangle without ends has the end weight `1`.** -/
theorem StatedTangle.endWeight_eq_one (c₀ : R) (hX : IsPreconnected X)
    (T : StatedTangle I X ℤˣ) (h : ∀ l, T.1.2 l = ∅) : T.endWeight c₀ = 1 := by
  obtain ⟨n, m, c, a, σ, hpar, hB, he⟩ := T.2
  rw [T.endWeight_eq c₀ hX hpar hB he]
  obtain rfl : m = 0 := by
    by_contra hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hmem : a 0 (endParam false, 0) ∈ bandEnds a σ (σ 0 false) :=
      mem_bandEnds_iff.2 ⟨(0, false), rfl, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
    rw [← he, h] at hmem
    exact hmem
  exact EndWeight.weight_zero c₀ _ _

/-- **Tangles with the same ends and the same arcs have the same end weight.**  If two stated
tangles with connected end locus have the same ends with the same labels, and every component
with ends of the first, but at most one, is contained in the second, then they have the same
end weight. -/
theorem StatedTangle.endWeight_eq_of_subset (c₀ : R) (hX : IsPreconnected X)
    {T T' : StatedTangle I X ℤˣ} (he : T.1.2 = T'.1.2) (h : IsTangleParam I X c a)
    (hB : T.1.1 = bandSystemSet c a)
    (hsub : ∃ j₁ : Option (Fin m), ∀ j : Fin m, some j ≠ j₁ → a j '' bandRect ⊆ T'.1.1) :
    T.endWeight c₀ = T'.endWeight c₀ := by
  obtain ⟨σ, hσ⟩ := T.exists_labels_of_bands_eq h hB
  obtain ⟨n', m', c', a', σ', h', hB', he'⟩ := T'.2
  rw [T.endWeight_eq c₀ hX h hB hσ, T'.endWeight_eq c₀ hX h' hB' he']
  refine h.weight_eq_of_subset c₀ h' hX (hσ.symm.trans (he.trans he')) ?_
  rw [← hB']
  exact hsub

/-- **The end weight is invariant under isotopy**, when the end locus is connected: during an
isotopy no two ends have the same height, so the order of the heights does not change. -/
theorem StatedTangle.IsotopicB.endWeight_eq (c₀ : R) (hX : IsPreconnected X)
    {T T' : StatedTangle I X ℤˣ} (h : T.IsotopicB T') : T.endWeight c₀ = T'.endWeight c₀ := by
  obtain ⟨n, m, c, a, σ, hsm, hpar, hT, hT'⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [T.endWeight_eq c₀ hX (hpar 0 h0) (congrArg Prod.fst hT) (congrArg Prod.snd hT),
    T'.endWeight_eq c₀ hX (hpar 1 h1) (congrArg Prod.fst hT') (congrArg Prod.snd hT')]
  refine EndWeight.weight_congr_order c₀ _ fun e e' => ?_
  by_cases hee : e = e'
  · subst hee
    simp
  have hcont : ∀ e : Fin m × Bool, ContinuousOn (fun u : ℝ => endHeight (a u) e) (Icc 0 1) := by
    intro e
    refine continuous_snd.comp_continuousOn ?_
    exact (hsm.2 e.1).continuousOn.comp (f := fun u : ℝ => (u, (endParam e.2, (0 : ℝ))))
      (by fun_prop) fun u _ => ⟨mem_univ _, endParam_mem_bandRect e.2 ⟨by norm_num, by norm_num⟩⟩
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, endHeight (a u) e' - endHeight (a u) e ≠ 0 := fun u hu h0' =>
    (hpar u hu).snd_ne_snd hX hee (endMid_mem (a u) e) (endMid_mem (a u) e')
      (sub_eq_zero.1 h0').symm
  have hc := (hcont e').sub (hcont e)
  rw [← sub_pos, ← sub_pos (b := endHeight (a 1) e)]
  exact ⟨pos_of_continuousOn_of_ne_zero hc hne h0 h1, pos_of_continuousOn_of_ne_zero hc hne h1 h0⟩

end Skein
