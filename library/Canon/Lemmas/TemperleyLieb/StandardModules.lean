import Canon.Lemmas.TemperleyLieb.CapAt
import Canon.Lemmas.TemperleyLieb.CapSpan
import Canon.TemperleyLieb.StandardLinkModule

/-!
# The two forms of the standard modules of the Temperley–Lieb algebras

The standard module `V_{n,p}` is a quotient of the combinations of diagrams with `n - 2 * p` bottom
points and `n` top points, in which the diagrams that are not monic are divided out, and it is also
the quotient of two steps of the filtration of the link module.  Cutting off the top half of a
diagram identifies them, as a monic diagram is determined by its top half.

## Main results

* `TemperleyLiebB.exists_standardModule_equiv`: the two modules are isomorphic, by top halves.
-/

open CategoryTheory Sum Set

universe u

noncomputable section

namespace TemperleyLiebB

variable {l m n p t : ℕ}

namespace Diagram

/-- The strands of a monic diagram lead from the bottom points to the defects of its top half, in
their order. -/
theorem IsMonic.exists_strictMono {d : Diagram t n} (h : d.IsMonic) : ∃ φ : Fin t → Fin n,
    StrictMono φ ∧ (∀ i, d.1 (inl i) = inr (φ i)) ∧ range φ = {j | d.top j = j} := by
  choose φ hφ using h
  have hφ' (i : Fin t) : d.1 (inr (φ i)) = inl i := by rw [← hφ, d.2.1]
  refine ⟨φ, fun i j hij => ?_, hφ, Set.ext fun j => ⟨?_, fun hj => ?_⟩⟩
  · by_contra hn
    have hne : φ i ≠ φ j := fun e => hij.ne (inl_injective (β := Fin n) (by rw [← hφ', e, hφ']))
    have hlt : φ j < φ i := (not_lt.1 hn).lt_of_ne hne.symm
    refine d.2.2.2 (inl i) (inl j) hij ?_ ?_
    · rw [hφ]
      exact j.2.trans_le (Nat.le_add_right _ _)
    · rw [hφ, hφ]
      change t + (n - 1 - (φ i : ℕ)) < t + (n - 1 - (φ j : ℕ))
      omega
  · rintro ⟨i, rfl⟩
    exact topHalf_of_inl (hφ' i)
  · obtain ⟨i, hi⟩ := isLeft_iff.1 ((topHalf_eq_self_iff d.isPairing j).1 hj)
    exact ⟨i, inr_injective (α := Fin t) (by rw [← hφ, ← hi, d.2.1])⟩

/-- A monic diagram is determined by its top half. -/
theorem IsMonic.eq_of_top_eq {d d' : Diagram t n} (h : d.IsMonic) (h' : d'.IsMonic)
    (e : d.top = d'.top) : d = d' := by
  obtain ⟨φ, hφ, hd, hr⟩ := h.exists_strictMono
  obtain ⟨φ', hφ', hd', hr'⟩ := h'.exists_strictMono
  obtain rfl : φ = φ' := (hφ.range_inj hφ').1 (by rw [hr, hr', e])
  refine Subtype.ext (funext fun w => ?_)
  rcases w with i | j
  · rw [hd, hd']
  · rcases hj : d.1 (inr j) with i | j'
    · obtain rfl : φ i = j := inr_injective (α := Fin t) (by rw [← hd, ← hj, d.2.1])
      rw [← hd', d'.2.1]
    · have h1 : d'.top j = j' := (congrFun e j).symm.trans (topHalf_of_inr hj)
      rcases hj' : d'.1 (inr j) with i | k
      · obtain rfl : j = j' := (topHalf_of_inl hj').symm.trans h1
        exact (d.2.2.1 _ hj).elim
      · exact congrArg inr (h1.symm.trans (topHalf_of_inr hj'))

/-- The top half of a stack is that of the upper diagram if all top points of the lower one are
joined to its bottom points. -/
theorem top_comp_of_top_eq_id {a : Diagram l m} (h : ∀ j, a.top j = j) (b : Diagram m n) :
    (a.comp b).top = b.top := by
  have h' := (stack_topHalf_congr a.isPairing (Diagram.id m).isPairing b.isPairing h).2
  exact funext fun j => (h' j).trans (congrFun (congrArg Diagram.top (id_comp b)) j)

/-- The top half of any diagram is that of a monic diagram. -/
theorem exists_isMonic_top_eq (D : Diagram m n) :
    ∃ (t : ℕ) (d : Diagram t n), d.IsMonic ∧ d.top = D.top := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h : D.IsMonic
    · exact ⟨m, D, h, rfl⟩
    · obtain ⟨a, a', ha⟩ := (not_isMonic_iff D).1 h
      obtain ⟨i, hi, hDi⟩ := D.2.exists_inl_succ ha
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      have hi' : i ≤ m := by omega
      obtain ⟨t, d, hd, e⟩ := ih m (by omega) ((cupAt i hi').comp D)
      refine ⟨t, d, hd, e.trans ?_⟩
      have e1 : (capAt i hi').comp ((cupAt i hi').comp D) = D := by
        rw [← comp_assoc, (capAt_comp_cupAt i hi').1, cupCap_comp_of_bottom_arc i hi D hDi]
      exact (top_comp_of_top_eq_id (fun j => rfl) _).symm.trans (congrArg Diagram.top e1)

/-- The link state that is the top half of a diagram with any number of bottom points. -/
def topState (d : Diagram m n) : LinkState n :=
  ⟨d.top, d.flip.comp d, funext (topHalf_stack_flipPartner d.isPairing)⟩

/-- A diagram with `n` top points and `t` bottom points has at least `(n - t) / 2` links at the top,
and exactly as many if and only if it is monic. -/
theorem le_add_two_mul_links (d : Diagram t n) :
    n ≤ t + 2 * d.topState.links ∧ (n = t + 2 * d.topState.links ↔ d.IsMonic) := by
  have h1 := two_mul_card_lt_add_card_fixed (topHalf_topHalf d.isPairing)
  have h2 : (Finset.univ.filter fun j => topHalf d.1 j = j).card =
      (Finset.univ.filter fun i => (d.1 (inl i)).isRight = true).card :=
    (congrArg Finset.card (Finset.filter_congr fun j _ => topHalf_eq_self_iff d.isPairing j)).trans
      (card_inr_isLeft_eq d.isPairing)
  have h3 : (Finset.univ.filter fun i => (d.1 (inl i)).isRight = true).card ≤ t :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_fin t)
  have h4 : (Finset.univ.filter fun i => (d.1 (inl i)).isRight = true).card = t ↔ d.IsMonic := by
    have h := Finset.card_filter_eq_iff (s := Finset.univ) (p := fun i => (d.1 (inl i)).isRight)
    rw [Finset.card_fin] at h
    exact h.trans (forall_congr' fun i => by simp [isRight_iff])
  have h5 : d.topState.links = (Finset.univ.filter fun j => j < topHalf d.1 j).card := rfl
  rw [← h4]
  omega

/-- The link states with `p` links on `t + 2 * p` points are the top halves of the monic diagrams
with `t` bottom points. -/
theorem exists_topState_eq (h : t + 2 * p = n) {s : LinkState n} (hs : s.links = p) :
    ∃ d : Diagram t n, d.topState = s := by
  obtain ⟨D, hD⟩ := s.2
  obtain ⟨t', d, hd, e⟩ := D.exists_isMonic_top_eq
  have e' : d.topState = s := Subtype.ext (e.trans hD)
  have h1 := d.le_add_two_mul_links.2.2 hd
  rw [e', hs] at h1
  obtain rfl : t = t' := by omega
  exact ⟨d, e'⟩

end Diagram

/-- The top halves of the diagrams in a combination. -/
def topStates (k : Type u) [CommRing k] (m n : ℕ) :
    (Diagram m n →₀ k) →ₗ[k] (LinkState n →₀ k) :=
  Finsupp.lmapDomain k k Diagram.topState

section Modules

variable (k : Type u) [CommRing k] (δ : k)

/-- Taking top halves respects the action of the algebra. -/
theorem topStates_compose (x : Diagram m n →₀ k) (a : Diagram n n →₀ k) :
    topStates k m n (compose δ x a) = linkAct k δ n a (topStates k m n x) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, LinearMap.add_apply]
  | single e r =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, LinearMap.add_apply, map_add, map_add, map_add, hx, hy]
    | single d s =>
      have h : ∀ j, topHalf (d.flip.comp d).1 j = topHalf d.1 j :=
        topHalf_stack_flipPartner d.isPairing
      obtain ⟨h1, h2⟩ := stack_topHalf_congr (d.flip.comp d).isPairing d.isPairing e.isPairing h
      have h3 : d.topState.concat e = ((d.comp e).topState, d.loops e) :=
        (d.topState.concat_eq _ (funext h) e).trans (Prod.ext (Subtype.ext (funext h2)) h1)
      rw [compose_single_single]
      simp only [topStates, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rw [linkAct_single_single, h3, mul_comm r s]

/-- The top halves of a combination of diagrams have at least `p` links. -/
theorem topStates_mem (h : t + 2 * p = n) (x : Diagram t n →₀ k) :
    linkModule.of k δ (topStates k t n x) ∈ linkFiltration k δ n p := by
  refine ⟨_, fun s hs => ?_, rfl⟩
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs)
  have := d.le_add_two_mul_links.1
  exact show p ≤ d.topState.links by omega

/-- The top halves of a combination of diagrams have more than `p` links exactly when none of the
diagrams is monic. -/
theorem topStates_mem_succ_iff (h : t + 2 * p = n) (x : Diagram t n →₀ k) :
    linkModule.of k δ (topStates k t n x) ∈ linkFiltration k δ n (p + 1) ↔ x ∈ capSpan k t n := by
  constructor
  · rintro ⟨w, hw, e⟩ d hd hm
    obtain rfl : w = topStates k t n x := e
    have h1 := d.le_add_two_mul_links.2.2 hm
    have h2 : topStates k t n x d.topState = x d := by
      classical
      refine (congrFun (congrArg _ (Finsupp.mapDomain.eq_1 _ _)) _).trans ?_
      rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single_of_mem d hd, Finsupp.single_eq_same]
      refine fun d' _ hne => Finsupp.single_eq_of_ne fun e => hne ?_
      exact (d'.le_add_two_mul_links.2.1 (e ▸ h1)).eq_of_top_eq hm (congrArg Subtype.val e.symm)
    have h3 : p + 1 ≤ d.topState.links :=
      hw (Finsupp.mem_support_iff.2 (h2.trans_ne (Finsupp.mem_support_iff.1 hd)))
    omega
  · refine fun hx => ⟨_, fun s hs => ?_, rfl⟩
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs)
    have h1 := d.le_add_two_mul_links.1
    have h2 : n ≠ t + 2 * d.topState.links := fun e => hx hd (d.le_add_two_mul_links.2.1 e)
    exact show p + 1 ≤ d.topState.links by omega

/-- Up to link states with more than `p` links, every element of the `p`-th step of the filtration
is the top half of a combination of diagrams. -/
theorem exists_sub_topStates_mem (h : t + 2 * p = n) {v : linkModule k δ n}
    (hv : v ∈ linkFiltration k δ n p) : ∃ x : Diagram t n →₀ k,
      v - linkModule.of k δ (topStates k t n x) ∈ linkFiltration k δ n (p + 1) := by
  classical
  obtain ⟨w, hw, rfl⟩ := hv
  obtain ⟨d₀, -⟩ := Diagram.exists_isMonic t p n h
  have hg (s : LinkState n) : ∃ d : Diagram t n, s.links = p → d.topState = s := by
    by_cases hs : s.links = p
    · exact (Diagram.exists_topState_eq h hs).imp fun _ e _ => e
    · exact ⟨d₀, fun e => (hs e).elim⟩
  choose g hg using hg
  have hr {s : LinkState n} (q : LinkState n → Prop) [DecidablePred q]
      (hs : s ∈ (w.filter q).support) : s ∈ w.support ∧ q s :=
    Finset.mem_filter.1 (Finsupp.support_filter q w ▸ hs)
  refine ⟨(w.filter fun s => s.links = p).mapDomain g, w.filter fun s => ¬ s.links = p, ?_, ?_⟩
  · intro s hs
    obtain ⟨h1, h2⟩ := hr _ hs
    exact lt_of_le_of_ne' (show p ≤ s.links from hw h1) h2
  · have e : topStates k t n ((w.filter fun s => s.links = p).mapDomain g) =
        w.filter fun s => s.links = p :=
      ((Finsupp.mapDomain_comp (f := g) (g := Diagram.topState)).symm.trans
        (Finsupp.mapDomain_congr fun s hs => hg s (hr _ hs).2)).trans Finsupp.mapDomain_id
    rw [e]
    exact eq_sub_of_add_eq' (Finsupp.filter_add_filter_not w _)

/-- **The two forms of the standard module agree.**  For `2 * p ≤ n` the quotient of the
combinations of diagrams with `n - 2 * p` bottom points and `n` top points is isomorphic to the
quotient of two steps of the filtration of the link module, by taking top halves. -/
theorem exists_standardModule_equiv (h : 2 * p ≤ n) :
    ∃ e : StandardModule k δ n p ≃ₗ[TL k δ n] standardLinkModule k δ n p,
      ∀ x : Diagram (n - 2 * p) n →₀ k, e (StandardModule.mk x) =
        standardLinkModule.mk k δ (linkModule.of k δ (topStates k _ n x))
          (topStates_mem k δ (Nat.sub_add_cancel h) x) := by
  let : Module (End (TLCat.obj k δ n)) (standardLinkModule k δ n p) :=
    inferInstanceAs (Module (TL k δ n) _)
  let f : (TLCat.obj k δ (n - 2 * p) ⟶ TLCat.obj k δ n) →ₗ[End (TLCat.obj k δ n)]
      standardLinkModule k δ n p :=
    { toFun := fun x => standardLinkModule.mk k δ (linkModule.of k δ (topStates k _ n x))
        (topStates_mem k δ (Nat.sub_add_cancel h) x)
      map_add' := fun x y => congrArg (Submodule.Quotient.mk (p := _))
        (Subtype.ext (map_add (topStates k _ n) x y))
      map_smul' := fun a x => congrArg (Submodule.Quotient.mk (p := _))
        (Subtype.ext (topStates_compose k δ x a)) }
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨x, hx⟩ := exists_sub_topStates_mem k δ (Nat.sub_add_cancel h) hv
    exact ⟨x, ((Submodule.Quotient.eq ((linkFiltration k δ n (p + 1)).submoduleOf _)).2 hx).symm⟩
  have hker : capSubmodule k δ (n - 2 * p) n = LinearMap.ker f := by
    ext x
    have h0 : f x = 0 ↔ linkModule.of k δ (topStates k _ n x) ∈ linkFiltration k δ n (p + 1) :=
      Submodule.Quotient.mk_eq_zero _
    exact (mem_capSubmodule_iff x).trans
      ((topStates_mem_succ_iff k δ (Nat.sub_add_cancel h) x).symm.trans h0.symm)
  let e : (_ ⧸ capSubmodule k δ (n - 2 * p) n) ≃ₗ[End (TLCat.obj k δ n)]
      standardLinkModule k δ n p :=
    (Submodule.quotEquivOfEq _ _ hker).trans (f.quotKerEquivOfSurjective hf)
  exact ⟨e, fun x => rfl⟩

end Modules

end TemperleyLiebB
