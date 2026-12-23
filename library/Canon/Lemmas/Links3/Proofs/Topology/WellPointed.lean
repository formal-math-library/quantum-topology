/-
Well-pointed spaces and good pairs.
-/
import Canon.Lemmas.Topology.WellPointed
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.CohomologyShift
import Canon.Published3.Topology.GoodPair

/-!
# Well-pointed spaces and good pairs

A point of a well-pointed space has a neighbourhood that is contracted to the point, inside itself,
by a deformation of the whole space.  So the point and the space form a good pair.  In a good pair
the deformation is only defined on the neighbourhood: on the circle with four points it does not
extend.

## Main results

* `Published3.Links.WellPointed.isWellPointed_iff`
* `Published3.Links.WellPointed.isGoodPair`
* `Published3.Links.WellPointed.exists_isGoodPair_not_isWellPointed`
-/

open Canon.ModTwoCochain Set unitInterval

namespace Published3.Links.WellPointed

variable {X : Type} [TopologicalSpace X] {x₀ : X}

/-- The deformation of a well-pointed space may run over the line or over the interval. -/
theorem isWellPointed_iff : IsWellPointed X x₀ ↔ (PointedTopCat.of X x₀).IsWellPointed := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨W, H, hW, hx, h0, hx₀, hHW, h1⟩
    exact ⟨W, ⟨fun p => H (p.2, p.1), H.continuous.comp (by fun_prop)⟩, hW, hx, h0,
      fun t => hx₀ t, fun t x hxW => hHW ⟨hxW, mem_univ _⟩, h1⟩
  · rintro ⟨V, h, hV, hx, h0, hx₀, hhV, h1⟩
    refine ⟨V, ⟨fun p => h (projIcc 0 1 zero_le_one p.2, p.1),
      h.continuous.comp (by fun_prop)⟩, hV, hx, fun x => ?_, fun t => hx₀ _,
      fun p hp => hhV _ _ hp.1, fun x hxV => ?_⟩
    · exact (congrArg (fun t => h (t, x)) (projIcc_left _)).trans (h0 x)
    · exact (congrArg (fun t => h (t, x)) (projIcc_right _)).trans (h1 x hxV)

/-- **The base point of a well-pointed space forms a good pair with it.** -/
theorem isGoodPair (h : IsWellPointed X x₀) : IsGoodPair {x₀} := by
  obtain ⟨hc, W, H, hW, hx, h0, hx₀, hHW, h1⟩ := h
  refine ⟨singleton_nonempty _, hc, W, hW.mem_nhdsSet.2 (singleton_subset_iff.2 hx),
    .const _ ⟨x₀, hx⟩, fun _ => rfl,
    ⟨⟨⟨fun p => ⟨H (p.2, p.1), hHW ⟨p.2.2, mem_univ _⟩⟩, by fun_prop⟩, ?_, ?_⟩, ?_⟩⟩
  · exact fun x => Subtype.ext (h0 x)
  · exact fun x => Subtype.ext (h1 x x.2)
  · rintro t ⟨x, hxW⟩ rfl
    exact Subtype.ext (hx₀ t)

/-- The circle with four points: two closed points `(false, i)`, and two open points `(true, j)`,
which lie in every neighbourhood of a closed point. -/
@[reducible]
def fourPointCircle : TopologicalSpace (Bool × Bool) where
  IsOpen V := ∀ i j, (false, i) ∈ V → (true, j) ∈ V
  isOpen_univ _ _ _ := trivial
  isOpen_inter _ _ hU hV i j h := ⟨hU i j h.1, hV i j h.2⟩
  isOpen_sUnion _ h i j := fun ⟨V, hV, hi⟩ => ⟨V, hV, h V hV i j hi⟩

/-- **Not every good pair of a point comes from a well-pointed space.**  A closed point of the
circle with four points has a neighbourhood with three points, which is contracted to it, but no
deformation of the whole circle moves a point. -/
theorem exists_isGoodPair_not_isWellPointed : ∃ (X : Type) (_ : TopologicalSpace X) (x₀ : X),
    IsGoodPair {x₀} ∧ ¬ IsWellPointed X x₀ := by
  let _ := fourPointCircle
  let star : Bool → Set (Bool × Bool) := fun i => {p | p = (false, i) ∨ p.1 = true}
  have hopen : ∀ j, IsOpen ({(true, j)} : Set (Bool × Bool)) := fun j i k h => by
    cases (Prod.mk.inj h).1
  have hstar : ∀ i, IsOpen (star i) := fun i k j _ => Or.inr rfl
  have hclosed : ∀ i, IsClosed ({(false, i)} : Set (Bool × Bool)) := fun i =>
    ⟨fun k j _ h => by cases (Prod.mk.inj h).1⟩
  refine ⟨Bool × Bool, _, (false, false), ⟨singleton_nonempty _, hclosed _, star false,
    (hstar false).mem_nhdsSet.2 (singleton_subset_iff.2 (Or.inl rfl)), .const _ ⟨_, Or.inl rfl⟩,
    fun _ => rfl, ?_⟩, ?_⟩
  · classical
    refine ⟨⟨⟨fun p => if p.1 = 1 then ⟨_, Or.inl rfl⟩ else p.2, continuous_def.2 ?_⟩, ?_, ?_⟩, ?_⟩
    · rintro _ ⟨V, hV, rfl⟩
      by_cases h : (false, false) ∈ V
      · convert isOpen_univ
        refine eq_univ_of_forall fun p => ?_
        have hp : (p.2 : Bool × Bool) ∈ V := by
          obtain ⟨_, ⟨i, j⟩, hp | hp⟩ := p
          · exact mem_of_eq_of_mem hp h
          · obtain rfl : i = true := hp
            exact hV false j h
        rw [mem_preimage, mem_preimage]
        split_ifs
        exacts [h, hp]
      · convert (isOpen_compl_singleton (x := (1 : I))).prod (hV.preimage continuous_subtype_val)
        ext p
        by_cases hp : p.1 = 1 <;> simp [hp, h]
    · exact fun x => if_neg zero_ne_one
    · exact fun x => if_pos rfl
    · rintro t ⟨_, _⟩ rfl
      exact ite_self _
  · rintro ⟨-, W, H, hW, hx, h0, -, -, h1⟩
    have hH : ∀ (t : ℝ) (i j : Bool) (V : Set (Bool × Bool)), IsOpen V →
        H ((false, i), t) ∈ V → H ((true, j), t) ∈ V := fun t i j V hV =>
      hV.preimage (H.continuous.comp (.prodMk_left t)) i j
    have hc : ∀ x, Continuous fun t => H (x, t) := fun x => H.continuous.comp (.prodMk_right x)
    let T : Set ℝ := {t | ∀ x, H (x, t) = x}
    have hT : IsClopen T := by
      constructor
      · have e : T = {t | (∀ i, H ((false, i), t) ∈ ({(false, i)} : Set (Bool × Bool))) ∧
            ∀ j, H ((true, j), t) ∈ ({(true, !j)} : Set (Bool × Bool))ᶜ} := by
          ext t
          refine ⟨fun h => ⟨fun i => h _, fun j hj => ?_⟩, fun h x => ?_⟩
          · exact Bool.not_ne_self j (Prod.mk.inj ((h _).symm.trans hj)).2.symm
          · obtain ⟨_ | _, i⟩ := x
            · exact h.1 i
            · have h2 : ∀ k, H ((true, i), t) ∈ star k := fun k =>
                hH t k i _ (hstar k) (Or.inl (h.1 k))
              have h3 := h.2 i
              generalize H ((true, i), t) = p at h2 h3 ⊢
              obtain ⟨_ | _, k⟩ := p
              · simpa [star] using h2 (!k)
              · simpa [eq_comm] using h3
        rw [e, ofPred_and, ofPred_forall, ofPred_forall]
        exact (isClosed_iInter fun i => (hclosed i).preimage (hc _)).inter
          (isClosed_iInter fun j => (hopen _).isClosed_compl.preimage (hc _))
      · have e : T = {t | (∀ j, H ((true, j), t) ∈ ({(true, j)} : Set (Bool × Bool))) ∧
            ∀ i, H ((false, i), t) ∈ star i} := by
          ext t
          refine ⟨fun h => ⟨fun j => h _, fun i => Or.inl (h _)⟩, fun h x => ?_⟩
          obtain ⟨_ | _, i⟩ := x
          · refine (h.2 i).resolve_right fun hi => ?_
            have h2 := hH t i (!(H ((false, i), t)).2) _ (hopen (H ((false, i), t)).2)
              (Prod.ext hi rfl)
            exact Bool.not_ne_self _ (Prod.mk.inj ((h.1 _).symm.trans h2)).2
          · exact h.1 i
        rw [e, ofPred_and, ofPred_forall, ofPred_forall]
        exact (isOpen_iInter_of_finite fun j => (hopen j).preimage (hc _)).inter
          (isOpen_iInter_of_finite fun i => (hstar i).preimage (hc _))
    have h2 : (1 : ℝ) ∈ T := hT.eq_univ ⟨0, h0⟩ ▸ mem_univ _
    have h3 := (h2 (true, true)).symm.trans (h1 _ (hW false true hx))
    cases (Prod.mk.inj h3).1

end Published3.Links.WellPointed
