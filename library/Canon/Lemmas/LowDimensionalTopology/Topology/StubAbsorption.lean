/-
Stubs on the floors of disjoint lenses do not change the space.
-/
import Canon.Lemmas.LowDimensionalTopology.Topology.LensStub
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Absorbing stubs

Finitely many lenses with cylinders under their floors, meeting a compact set in the lenses, which
are open in it but for their tops, and overlapping on tops only: the set with the stubs is
homeomorphic to the set, by a map that fixes what is off the lenses and their tops.

## Main results

* `LowDimensionalTopology.LensStub.exists_absorption`.
-/

open Set Function Topology

namespace LowDimensionalTopology.LensStub

/-- **Stubs on lenses are absorbed.** -/
theorem exists_absorption {X ι : Type*} [TopologicalSpace X] [T2Space X] [Finite ι] {Q : Set X}
    (hQ : IsCompact Q) {e : ι → ℂ × ℝ → X} (hc : ∀ k, ContinuousOn (e k) body)
    (hi : ∀ k, InjOn (e k) body) (heQ : ∀ k, ∀ p ∈ body, (e k p ∈ Q ↔ 0 ≤ p.2))
    (hdis : ∀ k l, ∀ p ∈ body, ∀ q ∈ body, e k p = e l q → ‖p.1‖ + p.2 < 1 → k = l)
    (hopen : ∀ k, ∃ O, IsOpen O ∧
      O ∩ Q = e k '' {p | p ∈ body ∧ 0 ≤ p.2 ∧ ‖p.1‖ + p.2 < 1}) :
    ∃ Θ : ↥(Q ∪ ⋃ k, e k '' body) ≃ₜ ↥Q,
      (∀ (k : ι) (x : ↥(Q ∪ ⋃ k, e k '' body)), ∀ p ∈ body, (x : X) = e k p →
        (Θ x : X) = e k (absorb p)) ∧
      ∀ x : ↥(Q ∪ ⋃ k, e k '' body),
        (∀ k, ∀ p ∈ body, (x : X) = e k p → ‖p.1‖ + p.2 = 1) → (Θ x : X) = x := by
  classical
  let f : X → X := fun x =>
    if h : ∃ q : ι × (ℂ × ℝ), q.2 ∈ body ∧ e q.1 q.2 = x ∧ ‖q.2.1‖ + q.2.2 < 1 then
      e h.choose.1 (absorb h.choose.2) else x
  -- the values of the map
  have hval : ∀ k, ∀ p ∈ body, f (e k p) = e k (absorb p) := fun k p hp => by
    simp only [f]
    split_ifs with h
    · obtain ⟨h1, h2, h3⟩ := h.choose_spec
      have hkl := hdis _ _ _ h1 p hp h2 h3
      rw [hkl] at h2 ⊢
      rw [hi _ h1 hp h2]
    · rw [(absorb_facts hp).2.1 (le_antisymm hp.2.2 (not_lt.1 fun hlt => h ⟨(k, p), hp, rfl, hlt⟩))]
  have hoff : ∀ x, (∀ k, ∀ p ∈ body, x = e k p → ‖p.1‖ + p.2 = 1) → f x = x := fun x hx => by
    simp only [f]
    rw [dif_neg]
    rintro ⟨⟨k, p⟩, hp, he, hlt⟩
    exact hlt.ne (hx k p hp he.symm)
  have hlens : ∀ p ∈ body, absorb p ∈ body ∧ 0 ≤ (absorb p).2 := fun p hp => by
    obtain ⟨h0, h1⟩ := (absorb_facts hp).1
    exact ⟨⟨by linarith, by linarith, h1⟩, h0⟩
  have hmem : ∀ x ∈ Q ∪ ⋃ k, e k '' body, f x ∈ Q := fun x hx => by
    by_cases h : ∃ k, ∃ p ∈ body, e k p = x
    · obtain ⟨k, p, hp, rfl⟩ := h
      rw [hval k p hp]
      exact (heQ k _ (hlens p hp).1).2 (hlens p hp).2
    · rw [hoff x fun k p hp he => absurd ⟨k, p, hp, he.symm⟩ h]
      exact hx.elim id fun hu => absurd (by simpa using hu) h
  -- it is continuous on the closed pieces
  choose O hO hOe using hopen
  let Q' : Set X := Q ∩ ⋂ k, (O k)ᶜ
  have hQ' : ∀ x ∈ Q', f x = x := fun x hx => hoff x fun k p hp he => by
    by_contra hne
    have h0 : 0 ≤ p.2 := (heQ k p hp).1 (he ▸ hx.1)
    exact mem_iInter.1 hx.2 k
      ((hOe k).ge ⟨p, ⟨hp, h0, lt_of_le_of_ne hp.2.2 hne⟩, he.symm⟩).1
  have hcover : Q ∪ (⋃ k, e k '' body) = Q' ∪ ⋃ k, e k '' body := by
    refine subset_antisymm (union_subset (fun x hx => ?_) subset_union_right)
      (union_subset_union_left _ inter_subset_left)
    by_cases h : ∀ k, x ∉ O k
    · exact Or.inl ⟨hx, mem_iInter.2 h⟩
    · obtain ⟨k, hk⟩ := not_forall.1 h
      obtain ⟨p, hp, rfl⟩ := (hOe k).le ⟨not_not.1 hk, hx⟩
      exact Or.inr (mem_iUnion.2 ⟨k, mem_image_of_mem _ hp.1⟩)
  have hfc : ContinuousOn f (Q ∪ ⋃ k, e k '' body) := by
    rw [hcover]
    refine ContinuousOn.union_of_isClosed (continuousOn_id.congr hQ') ?_
      (hQ.isClosed.inter (isClosed_iInter fun k => (hO k).isClosed_compl))
      (isClosed_iUnion_of_finite fun k => (isCompact_body.image_of_continuousOn (hc k)).isClosed)
    refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _)
      (fun k => (isCompact_body.image_of_continuousOn (hc k)).isClosed) fun k => ?_
    have : CompactSpace body := isCompact_iff_compactSpace.1 isCompact_body
    let g : body → ↥(e k '' body) := fun p => ⟨e k p, mem_image_of_mem _ p.2⟩
    have hg : IsQuotientMap g :=
      (((hc k).domRestrict.subtype_mk _).isClosedMap).isQuotientMap
          ((hc k).domRestrict.subtype_mk _)
        fun ⟨y, p, hp, hy⟩ => ⟨⟨p, hp⟩, Subtype.ext hy⟩
    rw [continuousOn_iff_continuous_domRestrict, hg.continuous_iff]
    rw [show (e k '' body).domRestrict f ∘ g = fun p : body => e k (absorb p) from
      funext fun p => hval k p p.2]
    exact (hc k).comp_continuous (continuousOn_absorb.domRestrict) fun p => (hlens p p.2).1
  have hbody : CompactSpace ↥(Q ∪ ⋃ k, e k '' body) := isCompact_iff_compactSpace.1
    (hQ.union (isCompact_iUnion fun k => isCompact_body.image_of_continuousOn (hc k)))
  let F : ↥(Q ∪ ⋃ k, e k '' body) → ↥Q := fun x => ⟨f x, hmem x x.2⟩
  have hFc : Continuous F := hfc.domRestrict.subtype_mk _
  -- strict points stay strict
  have hstrict : ∀ p ∈ body, ‖p.1‖ + p.2 < 1 → ‖(absorb p).1‖ + (absorb p).2 < 1 := fun p hp h =>
    lt_of_le_of_ne (absorb_facts hp).1.2 fun he => h.ne (by
      have h1 : absorb (absorb p) = absorb p := (absorb_facts (hlens p hp).1).2.1 he
      rw [absorb_injOn (hlens p hp).1 hp h1] at he
      exact he)
  have hFb : Bijective F := by
    refine ⟨fun x y hxy => Subtype.ext ?_, fun y => ?_⟩
    · have h : f x = f y := congrArg Subtype.val hxy
      by_cases hx : ∃ k, ∃ p ∈ body, e k p = x ∧ ‖p.1‖ + p.2 < 1 <;>
        by_cases hy : ∃ k, ∃ p ∈ body, e k p = y ∧ ‖p.1‖ + p.2 < 1
      · obtain ⟨k, p, hp, hpx, hlt⟩ := hx
        obtain ⟨l, q, hq, hqy, -⟩ := hy
        rw [← hpx, ← hqy] at h ⊢
        rw [hval k p hp, hval l q hq] at h
        obtain rfl := hdis k l _ (hlens p hp).1 _ (hlens q hq).1 h (hstrict p hp hlt)
        rw [absorb_injOn hp hq (hi k (hlens p hp).1 (hlens q hq).1 h)]
      · obtain ⟨k, p, hp, hpx, hlt⟩ := hx
        rw [← hpx, hval k p hp, hoff y fun l q hq he => le_antisymm hq.2.2
          (not_lt.1 fun h' => hy ⟨l, q, hq, he.symm, h'⟩)] at h
        exact absurd ⟨k, _, (hlens p hp).1, h, hstrict p hp hlt⟩ hy
      · obtain ⟨k, p, hp, hpy, hlt⟩ := hy
        rw [← hpy, hval k p hp, hoff x fun l q hq he => le_antisymm hq.2.2
          (not_lt.1 fun h' => hx ⟨l, q, hq, he.symm, h'⟩)] at h
        exact absurd ⟨k, _, (hlens p hp).1, h.symm, hstrict p hp hlt⟩ hx
      · rwa [hoff x fun l q hq he => le_antisymm hq.2.2
            (not_lt.1 fun h' => hx ⟨l, q, hq, he.symm, h'⟩),
          hoff y fun l q hq he => le_antisymm hq.2.2
            (not_lt.1 fun h' => hy ⟨l, q, hq, he.symm, h'⟩)] at h
    · by_cases hy : (y : X) ∈ Q'
      · exact ⟨⟨y, Or.inl y.2⟩, Subtype.ext (hQ' _ hy)⟩
      · rw [mem_inter_iff, mem_iInter] at hy
        obtain ⟨k, hk⟩ := not_forall.1 fun h => hy ⟨y.2, h⟩
        obtain ⟨p, hp, hpy⟩ := (hOe k).le ⟨not_not.1 hk, y.2⟩
        obtain ⟨q, hq, hqp⟩ := exists_absorb_eq hp.2.1 hp.1.2.2
        exact ⟨⟨e k q, Or.inr (mem_iUnion.2 ⟨k, mem_image_of_mem _ hq⟩)⟩,
          Subtype.ext (by show f (e k q) = y; rw [hval k q hq, hqp, hpy])⟩
  refine ⟨hFc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hFb), fun k x p hp he => ?_,
    fun x hx => hoff x hx⟩
  show f x = _
  rw [he, hval k p hp]

end LowDimensionalTopology.LensStub
