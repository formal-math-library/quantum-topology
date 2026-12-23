/-
The faces of spheres for bistellar moves: purity, connectedness and the Euler characteristic.
-/
import Canon.Lemmas.SimplicialComplex.Pachner.Sphere
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The faces of spheres for bistellar moves

An admissible exchange replaces the faces `A ∪ w`, `w` a proper subset of `Q`, by the faces
`Q ∪ w`, `w` a proper subset of `A`. So the properties of the boundary of a simplex kept by
such exchanges hold in every sphere.

* `Pachner.IsAdmissible.mem_exchange_iff`: the faces after an admissible exchange.
* `Pachner.IsSphere.exists_facet`: every face lies in a facet.
* `Pachner.IsSphere.connected`: the facets are connected through ridges.
* `Pachner.IsSphere.euler`: the reduced Euler characteristic.
* `Pachner.IsSphere.exists_pair`: a sphere of dimension zero consists of two points.
-/

open Finset

namespace Pachner

variable {V : Type*} [DecidableEq V] {K : Set (Finset V)} {A Q t : Finset V} {d : ℕ}

/-- The faces at `A` before an admissible exchange. -/
theorem IsAdmissible.mem_iff_of_subset (hadm : IsAdmissible (some d) K A Q)
    (h : IsExchange K A Q) (hK : IsFiniteComplex K) (hA : A ⊆ t) :
    t ∈ K ↔ t \ A ⊂ Q := by
  have e : A ∪ t \ A = t := union_sdiff_of_subset hA
  constructor
  · intro ht
    refine ⟨?_, fun hs => h.not_subset hK ht (hs.trans sdiff_subset)⟩
    refine sdiff_eq_empty_iff_subset.1 ((hadm d rfl).2 _ ?_ disjoint_sdiff ?_)
    · exact disjoint_sdiff.mono_right sdiff_subset
    · exact hK.mem_of_subset ht (union_subset hA (sdiff_subset.trans sdiff_subset))
  · intro ht
    rw [← e]
    refine h.union_mem _ disjoint_sdiff ht.2 ?_
    rw [sdiff_eq_empty_iff_subset.2 ht.1, union_empty]
    exact h.mem

/-- The faces after an admissible exchange: the old ones without `A` and those at `Q` inside
`A ∪ Q`. -/
theorem IsAdmissible.mem_exchange_iff (hadm : IsAdmissible (some d) K A Q)
    (h : IsExchange K A Q) (hK : IsFiniteComplex K) :
    t ∈ exchange K A Q ↔ (t ∈ K ∧ ¬A ⊆ t) ∨ (Q ⊆ t ∧ t \ Q ⊂ A) := by
  rw [mem_exchange]
  constructor
  · rintro ⟨hA, ht | hm⟩
    · exact Or.inl ⟨ht, hA⟩
    · by_cases hQ : Q ⊆ t
      · refine Or.inr ⟨hQ, ?_, fun hs => hA (hs.trans sdiff_subset)⟩
        have hw := (hadm d rfl).2 ((t \ Q) \ A) disjoint_sdiff
          (disjoint_sdiff.mono_right sdiff_subset)
          (hK.mem_of_subset hm (union_subset_union_right sdiff_subset))
        exact sdiff_eq_empty_iff_subset.1 hw
      · exact Or.inl ⟨hK.mem_of_subset (h.union_mem' hQ hm) subset_union_right, hA⟩
  · rintro (⟨ht, hA⟩ | ⟨hQ, hsub⟩)
    · exact ⟨hA, Or.inl ht⟩
    · refine ⟨fun hs => hsub.2 fun x hx => mem_sdiff.2
        ⟨hs hx, disjoint_left.1 h.disjoint hx⟩, Or.inr ?_⟩
      rw [union_eq_left.2 hsub.1]
      exact h.mem

/-- The alternating sum over the proper subsets of a nonempty set. -/
theorem sum_ssubsets_neg_one_pow {s : Finset V} (hs : s.Nonempty) :
    ∑ w ∈ s.ssubsets, (-1 : ℤ) ^ w.card = -(-1) ^ s.card := by
  have h := sum_powerset_neg_one_pow_card_of_nonempty hs
  rw [← add_sum_erase _ _ (mem_powerset_self s)] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Two facets with a common ridge. -/
def RidgeAdj (L : Set (Finset V)) (d : ℕ) (f g : Finset V) : Prop :=
  f ∈ L ∧ g ∈ L ∧ f.card = d ∧ g.card = d ∧ (f ∩ g).card + 1 = d

/-- Each facet at a face of the boundary of a simplex omits one vertex. -/
theorem exists_erase_of_mem_boundary {Δ : Finset V} (hΔ : Δ.card = d + 1)
    (ht : t ∈ boundary Δ) : ∃ v ∈ Δ, t ⊆ Δ.erase v ∧ (t.card = d → t = Δ.erase v) := by
  obtain ⟨v, hv, hvt⟩ := not_subset.1 ht.2
  refine ⟨v, hv, fun x hx => mem_erase.2 ⟨fun e => hvt (e ▸ hx), ht.1 hx⟩, fun hc => ?_⟩
  exact eq_of_subset_of_card_le (fun x hx => mem_erase.2 ⟨fun e => hvt (e ▸ hx), ht.1 hx⟩)
    (by rw [card_erase_of_mem hv]; omega)

namespace IsSphere

variable {L : Set (Finset V)}

/-- Every face of a sphere lies in a facet. -/
theorem exists_facet (h : IsSphere d L) (ht : t ∈ L) : ∃ g ∈ L, t ⊆ g ∧ g.card = d := by
  obtain ⟨Δ, hΔ, hch⟩ := h
  induction hch generalizing t with
  | refl =>
    obtain ⟨v, hv, hsub, -⟩ := exists_erase_of_mem_boundary hΔ ht
    exact ⟨_, erase_ssubset hv, hsub, by rw [card_erase_of_mem hv]; omega⟩
  | @tail L₀ L₁ _ hstep ih =>
    obtain ⟨hK, ⟨A, Q, hAQ, hadm, rfl⟩ | ⟨π, rfl⟩⟩ := hstep
    · -- a new facet at every set inside `A ∪ Q` without `A`
      have key : ∀ {t}, t ⊆ A ∪ Q → ¬A ⊆ t →
          ∃ g ∈ exchange L₀ A Q, t ⊆ g ∧ g.card = d := by
        intro t hsub hA
        obtain ⟨a, ha, hat⟩ := not_subset.1 hA
        have hd := hAQ.disjoint
        refine ⟨Q ∪ A.erase a, (hadm.mem_exchange_iff hAQ hK).2 (Or.inr
          ⟨subset_union_left, ?_⟩), fun x hx => ?_, ?_⟩
        · rw [union_sdiff_left, sdiff_eq_self_of_disjoint (hd.mono_left (erase_subset a A))]
          exact erase_ssubset ha
        · rcases mem_union.1 (hsub hx) with hxA | hxQ
          · exact mem_union_right _ (mem_erase.2 ⟨fun e => hat (e ▸ hx), hxA⟩)
          · exact mem_union_left _ hxQ
        · rw [card_union_of_disjoint (hd.symm.mono_right (erase_subset a A)),
            card_erase_of_mem ha]
          have := (hadm d rfl).1
          have := card_pos.2 ⟨a, ha⟩
          omega
      rcases (hadm.mem_exchange_iff hAQ hK).1 ht with ⟨ht, hA⟩ | ⟨-, hsub⟩
      · obtain ⟨g, hg, htg, hgd⟩ := ih ht
        by_cases hAg : A ⊆ g
        · refine key (htg.trans fun x hx => ?_) hA
          by_cases hxA : x ∈ A
          · exact mem_union_left _ hxA
          · exact mem_union_right _ (((hadm.mem_iff_of_subset hAQ hK hAg).1 hg).1
              (mem_sdiff.2 ⟨hx, hxA⟩))
        · exact ⟨g, (hadm.mem_exchange_iff hAQ hK).2 (Or.inl ⟨hg, hAg⟩), htg, hgd⟩
      · refine key (fun x hx => ?_) fun hs => hsub.2 fun x hx =>
          mem_sdiff.2 ⟨hs hx, disjoint_left.1 hAQ.disjoint hx⟩
        by_cases hxQ : x ∈ Q
        · exact mem_union_right _ hxQ
        · exact mem_union_left _ (hsub.1 (mem_sdiff.2 ⟨hx, hxQ⟩))
    · obtain ⟨s, hs, rfl⟩ := ht
      obtain ⟨g, hg, hsg, hgd⟩ := ih hs
      exact ⟨g.image π, ⟨g, hg, rfl⟩, image_subset_image hsg,
        by rw [card_image_of_injective _ π.injective, hgd]⟩

/-- The facets of a sphere are connected through ridges. -/
theorem connected (h : IsSphere d L) {f g : Finset V} (hf : f ∈ L) (hfd : f.card = d)
    (hg : g ∈ L) (hgd : g.card = d) : Relation.ReflTransGen (RidgeAdj L d) f g := by
  obtain ⟨Δ, hΔ, hch⟩ := h
  induction hch generalizing f g with
  | refl =>
    obtain ⟨u, hu, -, hfe⟩ := exists_erase_of_mem_boundary hΔ hf
    obtain ⟨v, hv, -, hge⟩ := exists_erase_of_mem_boundary hΔ hg
    obtain rfl := hfe hfd
    obtain rfl := hge hgd
    obtain rfl | huv := eq_or_ne u v
    · exact .refl
    refine .single ⟨hf, hg, hfd, hgd, ?_⟩
    rw [show Δ.erase u ∩ Δ.erase v = (Δ.erase u).erase v by grind,
      card_erase_of_mem (mem_erase.2 ⟨huv.symm, hv⟩), hfd]
    have : 1 ≤ d := hfd ▸ card_pos.2 ⟨v, mem_erase.2 ⟨huv.symm, hv⟩⟩
    omega
  | @tail L₀ L₁ _ hstep ih =>
    obtain ⟨hK, ⟨A, Q, hAQ, hadm, rfl⟩ | ⟨π, rfl⟩⟩ := hstep
    · obtain ⟨hcard, -⟩ := hadm d rfl
      have hd := hAQ.disjoint
      set N : V → Finset V := fun a => Q ∪ A.erase a
      have hN : ∀ a ∈ A, N a ∈ exchange L₀ A Q ∧ (N a).card = d := fun a ha => by
        refine ⟨(hadm.mem_exchange_iff hAQ hK).2 (Or.inr ⟨subset_union_left, ?_⟩), ?_⟩
        · rw [union_sdiff_left, sdiff_eq_self_of_disjoint (hd.mono_left (erase_subset a A))]
          exact erase_ssubset ha
        · rw [card_union_of_disjoint (hd.symm.mono_right (erase_subset a A)),
            card_erase_of_mem ha]
          have := card_pos.2 ⟨a, ha⟩
          omega
      have hNN : ∀ a ∈ A, ∀ b ∈ A,
          Relation.ReflTransGen (RidgeAdj (exchange L₀ A Q) d) (N a) (N b) := by
        intro a ha b hb
        obtain rfl | hab := eq_or_ne a b
        · exact .refl
        refine .single ⟨(hN a ha).1, (hN b hb).1, (hN a ha).2, (hN b hb).2, ?_⟩
        rw [show N a ∩ N b = Q ∪ (A.erase a).erase b by grind,
          card_union_of_disjoint (hd.symm.mono_right ((erase_subset _ _).trans (erase_subset _ _))),
          card_erase_of_mem (mem_erase.2 ⟨hab.symm, hb⟩), card_erase_of_mem ha]
        have : 1 < A.card := one_lt_card.2 ⟨a, ha, b, hb, hab⟩
        omega
      -- an old facet is its own representative, or any new one
      let Rep : Finset V → Finset V → Prop := fun r x =>
        (r = x ∧ ¬A ⊆ r) ∨ (A ⊆ r ∧ ∃ a ∈ A, x = N a)
      have hrep : ∀ {r x y}, r ∈ L₀ → r.card = d → Rep r x → Rep r y →
          Relation.ReflTransGen (RidgeAdj (exchange L₀ A Q) d) x y := by
        rintro r x y - - (⟨rfl, hA⟩ | ⟨hA, a, ha, rfl⟩) (⟨rfl, hA'⟩ | ⟨hA', b, hb, rfl⟩)
        · exact .refl
        · exact absurd hA' hA
        · exact absurd hA hA'
        · exact hNN a ha b hb
      have hex : ∀ r, ∃ x, Rep r x := fun r => by
        by_cases hA : A ⊆ r
        · obtain ⟨a, ha⟩ := hAQ.nonempty_left
          exact ⟨_, Or.inr ⟨hA, a, ha, rfl⟩⟩
        · exact ⟨r, Or.inl ⟨rfl, hA⟩⟩
      -- an old facet next to a removed one is next to a new one
      have hbd : ∀ {r s}, RidgeAdj L₀ d r s → ¬A ⊆ r → A ⊆ s →
          ∃ a ∈ A, RidgeAdj (exchange L₀ A Q) d r (N a) := by
        rintro r s ⟨hr, hs, hrd, hsd, hrs⟩ hAr hAs
        obtain ⟨a, ha, har⟩ := not_subset.1 hAr
        have hsA := (hadm.mem_iff_of_subset hAQ hK hAs).1 hs
        have hin : r ∩ s = s.erase a := eq_of_subset_of_card_le
          (fun x hx => mem_erase.2 ⟨fun e => har (e ▸ (mem_inter.1 hx).1), (mem_inter.1 hx).2⟩)
          (by rw [card_erase_of_mem (hAs ha), hsd]; omega)
        refine ⟨a, ha, (hadm.mem_exchange_iff hAQ hK).2 (Or.inl ⟨hr, hAr⟩), (hN a ha).1, hrd,
          (hN a ha).2, ?_⟩
        have hle : r ∩ s ⊆ r ∩ N a := by
          intro x hx
          refine mem_inter.2 ⟨(mem_inter.1 hx).1, ?_⟩
          rw [hin, mem_erase] at hx
          by_cases hxA : x ∈ A
          · exact mem_union_right _ (mem_erase.2 ⟨hx.1, hxA⟩)
          · exact mem_union_left _ (hsA.1 (mem_sdiff.2 ⟨hx.2, hxA⟩))
        have hlt : r ∩ N a ⊂ r := by
          refine ⟨inter_subset_left, fun hs' => hAQ.not_subset hK hr ?_⟩
          have e : r = N a := eq_of_subset_of_card_le (hs'.trans inter_subset_right)
            (by rw [(hN a ha).2, hrd])
          exact e.symm ▸ subset_union_left
        have := card_le_card hle
        have := card_lt_card hlt
        omega
      have step : ∀ {r s x y}, RidgeAdj L₀ d r s → Rep r x → Rep s y →
          Relation.ReflTransGen (RidgeAdj (exchange L₀ A Q) d) x y := by
        rintro r s x y hrs (⟨rfl, hr⟩ | ⟨hr, a, ha, rfl⟩) (⟨rfl, hs⟩ | ⟨hs, b, hb, rfl⟩)
        · obtain ⟨h1, h2, h3, h4, h5⟩ := hrs
          exact .single ⟨(hadm.mem_exchange_iff hAQ hK).2 (Or.inl ⟨h1, hr⟩),
            (hadm.mem_exchange_iff hAQ hK).2 (Or.inl ⟨h2, hs⟩), h3, h4, h5⟩
        · obtain ⟨c, hc, hadj⟩ := hbd hrs hr hs
          exact (Relation.ReflTransGen.single hadj).trans (hNN c hc b hb)
        · obtain ⟨c, hc, h1, h2, h3, h4, h5⟩ := hbd (r := s) (s := r)
            ⟨hrs.2.1, hrs.1, hrs.2.2.2.1, hrs.2.2.1, inter_comm r s ▸ hrs.2.2.2.2⟩ hs hr
          exact (hNN a ha c hc).trans
            (.single ⟨h2, h1, h4, h3, inter_comm (N c) s ▸ h5⟩)
        · exact hNN a ha b hb
      have path : ∀ {r s}, r ∈ L₀ → r.card = d → Relation.ReflTransGen (RidgeAdj L₀ d) r s →
          ∀ x y, Rep r x → Rep s y →
            Relation.ReflTransGen (RidgeAdj (exchange L₀ A Q) d) x y := by
        intro r s hr hrd hp
        induction hp with
        | refl => exact fun x y => hrep hr hrd
        | @tail p q _ hpq ihp =>
          intro x y hx hy
          obtain ⟨z, hz⟩ := hex p
          exact (ihp x z hx hz).trans (step hpq hz hy)
      have origin : ∀ {x}, x ∈ exchange L₀ A Q → x.card = d →
          ∃ r, r ∈ L₀ ∧ r.card = d ∧ Rep r x := by
        intro x hx hxd
        rcases (hadm.mem_exchange_iff hAQ hK).1 hx with ⟨hx', hA⟩ | ⟨hQx, hsub⟩
        · exact ⟨x, hx', hxd, Or.inl ⟨rfl, hA⟩⟩
        · obtain ⟨a, ha, hax⟩ := not_subset.1 hsub.2
          obtain ⟨q, hq⟩ := hAQ.nonempty_right
          refine ⟨A ∪ Q.erase q, (hadm.mem_iff_of_subset hAQ hK subset_union_left).2 ?_, ?_,
            Or.inr ⟨subset_union_left, a, ha, ?_⟩⟩
          · rw [union_sdiff_left, sdiff_eq_self_of_disjoint (hd.symm.mono_left (erase_subset q Q))]
            exact erase_ssubset hq
          · rw [card_union_of_disjoint (hd.mono_right (erase_subset q Q)), card_erase_of_mem hq]
            have := card_pos.2 ⟨q, hq⟩
            omega
          · refine eq_of_subset_of_card_le (fun y hy => ?_) (by rw [(hN a ha).2, hxd])
            by_cases hyQ : y ∈ Q
            · exact mem_union_left _ hyQ
            · have hyA := mem_sdiff.2 ⟨hy, hyQ⟩
              exact mem_union_right _ (mem_erase.2 ⟨fun e => hax (e ▸ hyA), hsub.1 hyA⟩)
      obtain ⟨r, hr, hrd, hrf⟩ := origin hf hfd
      obtain ⟨s, hs, hsd, hsg⟩ := origin hg hgd
      exact path hr hrd (ih hr hrd hs hsd) f g hrf hsg
    · obtain ⟨f, hf, rfl⟩ := hf
      obtain ⟨g, hg, rfl⟩ := hg
      rw [card_image_of_injective _ π.injective] at hfd hgd
      refine (ih hf hfd hg hgd).lift (Finset.image π) ?_
      rintro r s ⟨h1, h2, h3, h4, h5⟩
      exact ⟨⟨r, h1, rfl⟩, ⟨s, h2, rfl⟩, by rw [card_image_of_injective _ π.injective, h3],
        by rw [card_image_of_injective _ π.injective, h4],
        by rw [← image_inter _ _ π.injective, card_image_of_injective _ π.injective, h5]⟩

/-- The reduced Euler characteristic of a sphere, over any finite set of its faces. -/
theorem euler (h : IsSphere d L) {S : Finset (Finset V)} (hS : ∀ t, t ∈ S ↔ t ∈ L) :
    ∑ t ∈ S, (-1 : ℤ) ^ t.card = (-1) ^ d := by
  obtain ⟨Δ, hΔ, hch⟩ := h
  induction hch generalizing S with
  | refl =>
    obtain rfl : S = Δ.ssubsets := by
      ext t
      rw [hS, mem_ssubsets]
      rfl
    exact sum_ssubsets_neg_one_pow (card_pos.1 (by omega)) |>.trans (by
      rw [hΔ, pow_succ]; ring)
  | @tail L₀ L₁ hL₀ hstep ih =>
    obtain ⟨hK, ⟨A, Q, hAQ, hadm, rfl⟩ | ⟨π, rfl⟩⟩ := hstep
    · obtain ⟨U, hU⟩ := hK.bounded
      classical
      set S₀ := U.powerset.filter (· ∈ L₀)
      have hS₀ : ∀ t, t ∈ S₀ ↔ t ∈ L₀ := fun t => by
        simp only [S₀, mem_filter, mem_powerset, and_iff_right_iff_imp]
        exact hU t
      have e₀ : S₀ = S₀.filter (¬A ⊆ ·) ∪ Q.ssubsets.image (A ∪ ·) := by
        ext t
        simp only [mem_union, mem_filter, mem_image, mem_ssubsets, hS₀]
        refine ⟨fun ht => ?_, ?_⟩
        · by_cases hA : A ⊆ t
          · exact Or.inr ⟨t \ A, (hadm.mem_iff_of_subset hAQ hK hA).1 ht,
              union_sdiff_of_subset hA⟩
          · exact Or.inl ⟨ht, hA⟩
        · rintro (⟨ht, -⟩ | ⟨w, hw, rfl⟩)
          · exact ht
          · refine (hadm.mem_iff_of_subset hAQ hK subset_union_left).2 ?_
            rwa [union_sdiff_left,
              sdiff_eq_self_of_disjoint (hAQ.disjoint.symm.mono_left hw.subset)]
      have e₁ : S = S₀.filter (¬A ⊆ ·) ∪ A.ssubsets.image (Q ∪ ·) := by
        ext t
        simp only [mem_union, mem_filter, mem_image, mem_ssubsets, hS, hS₀,
          hadm.mem_exchange_iff hAQ hK]
        refine or_congr Iff.rfl ⟨fun ⟨hQ, ht⟩ => ⟨t \ Q, ht, union_sdiff_of_subset hQ⟩, ?_⟩
        rintro ⟨w, hw, rfl⟩
        refine ⟨subset_union_left, ?_⟩
        rwa [union_sdiff_left, sdiff_eq_self_of_disjoint (hAQ.disjoint.mono_left hw.subset)]
      have sum_img : ∀ {B C : Finset V}, Disjoint B C → C.Nonempty →
          ∑ t ∈ C.ssubsets.image (B ∪ ·), (-1 : ℤ) ^ t.card =
            -((-1) ^ B.card * (-1) ^ C.card) := by
        intro B C hBC hC
        rw [sum_image]
        · rw [sum_congr rfl fun w hw => by
            rw [card_union_of_disjoint (hBC.mono_right (mem_ssubsets.1 hw).subset), pow_add],
            ← mul_sum, sum_ssubsets_neg_one_pow hC]
          ring
        · intro a ha b hb hab
          have := congrArg (· \ B) hab
          simp only [union_sdiff_left] at this
          rwa [sdiff_eq_self_of_disjoint (hBC.symm.mono_left (mem_ssubsets.1 ha).subset),
            sdiff_eq_self_of_disjoint (hBC.symm.mono_left (mem_ssubsets.1 hb).subset)] at this
      have hdisj₀ : Disjoint (S₀.filter (¬A ⊆ ·)) (Q.ssubsets.image (A ∪ ·)) := by
        rw [disjoint_left]
        intro t ht hm
        obtain ⟨w, -, rfl⟩ := mem_image.1 hm
        exact (mem_filter.1 ht).2 subset_union_left
      have hdisj₁ : Disjoint (S₀.filter (¬A ⊆ ·)) (A.ssubsets.image (Q ∪ ·)) := by
        rw [disjoint_left]
        intro t ht hm
        obtain ⟨w, -, rfl⟩ := mem_image.1 hm
        exact hAQ.not_subset hK ((hS₀ _).1 (mem_filter.1 ht).1) subset_union_left
      have key := ih hS₀
      rw [e₀, sum_union hdisj₀, sum_img hAQ.disjoint hAQ.nonempty_right] at key
      rw [e₁, sum_union hdisj₁, sum_img hAQ.disjoint.symm hAQ.nonempty_left]
      linear_combination key
    · classical
      obtain ⟨T, rfl⟩ : ∃ T : Finset (Finset V), S = T.image (Finset.image π) :=
        ⟨S.image (Finset.image π.symm), by
          rw [image_image]
          conv_lhs => rw [← image_id (s := S)]
          exact image_congr fun s _ => by simp [image_image]⟩
      rw [sum_image fun a _ b _ => fun h => image_injective π.injective h]
      simp only [card_image_of_injective _ π.injective]
      exact ih fun t => by
        have := hS (t.image π)
        rwa [(image_injective π.injective).mem_finset_image, Pachner.rename,
          (image_injective π.injective).mem_set_image] at this

/-- A sphere of dimension zero consists of two points. -/
theorem exists_pair (h : IsSphere 1 L) : ∃ x y, x ≠ y ∧ ∀ z, {z} ∈ L ↔ z = x ∨ z = y := by
  obtain ⟨Δ, hΔ, hch⟩ := h
  induction hch with
  | refl =>
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hΔ
    refine ⟨x, y, hxy, fun z => ?_⟩
    simp only [mem_boundary, singleton_subset_iff, mem_insert, mem_singleton, and_iff_left_iff_imp]
    exact fun _ hs => hxy ((mem_singleton.1 (hs (mem_insert_self x _))).trans
      (mem_singleton.1 (hs (by simp))).symm)
  | @tail L₀ L₁ _ hstep ih =>
    obtain ⟨x, y, hxy, hiff⟩ := ih
    obtain ⟨hK, ⟨A, Q, hAQ, hadm, rfl⟩ | ⟨π, rfl⟩⟩ := hstep
    · obtain ⟨hcard, -⟩ := hadm 1 rfl
      obtain ⟨a, rfl⟩ := card_eq_one.1 (show A.card = 1 by
        have := hAQ.nonempty_left.card_pos
        have := hAQ.nonempty_right.card_pos
        omega)
      obtain ⟨q, rfl⟩ := card_eq_one.1 (show Q.card = 1 by
        have := hAQ.nonempty_right.card_pos
        simp at hcard
        omega)
      have hq : q ≠ x ∧ q ≠ y := by
        constructor <;> rintro rfl <;> exact hAQ.not_mem ((hiff q).2 (by tauto))
      have hz : ∀ z, {z} ∈ exchange L₀ {a} {q} ↔ ({z} ∈ L₀ ∧ z ≠ a) ∨ z = q :=
        fun z => by
          rw [hadm.mem_exchange_iff hAQ hK, singleton_subset_iff, singleton_subset_iff,
            mem_singleton, mem_singleton]
          refine or_congr (and_congr_right fun _ => ⟨fun h e => h e.symm, fun h e => h e.symm⟩)
            ⟨fun h => h.1.symm, fun h => ⟨h.symm, ?_⟩⟩
          rw [h, sdiff_self]
          exact (singleton_nonempty a).empty_ssubset
      rcases (hiff a).1 hAQ.mem with rfl | rfl
      · refine ⟨q, y, hq.2, fun z => ?_⟩
        rw [hz, hiff]
        grind
      · refine ⟨x, q, Ne.symm hq.1, fun z => ?_⟩
        rw [hz, hiff]
        grind
    · refine ⟨π x, π y, π.injective.ne hxy, fun z => ?_⟩
      obtain ⟨w, rfl⟩ := π.surjective z
      rw [← image_singleton π w, Pachner.rename, (image_injective π.injective).mem_set_image, hiff]
      simp

end IsSphere

end Pachner
