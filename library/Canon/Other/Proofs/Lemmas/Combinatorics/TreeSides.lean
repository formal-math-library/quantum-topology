import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Relation

/-!
# Cubic trees and the sides of their edges

In a cubic tree every edge splits the vertices into two infinite sides. For two edges the four
intersections of their sides are empty or infinite, and which of them are finite determines where
the edges lie with respect to each other. So two cubic trees on one set of edges in which the same
intersections are finite have the same stars.

## Main results

* `Canon.SideSystem.infinite_quadrant`: a nonempty intersection of two sides is infinite;
* `Canon.SideSystem.existsUnique_star_eq`: the stars are determined by the finite intersections.
-/

open Set Relation

namespace Canon

/-- A connected cubic graph with a two-valued side function for each edge, changing exactly along
this edge: a cubic tree. -/
structure SideSystem (W Ed : Type*) where
  /-- The three edges at a vertex. -/
  star : W → Finset Ed
  /-- The side of a vertex with respect to an edge. -/
  side : Ed → W → Bool
  card_star : ∀ w, (star w).card = 3
  exists_mem : ∀ e, ∃ w, e ∈ star w
  exists_other : ∀ {w e}, e ∈ star w → ∃ w', w' ≠ w ∧ e ∈ star w'
  eq_of_mem : ∀ {u v x e}, e ∈ star u → e ∈ star v → e ∈ star x → u ≠ v → x = u ∨ x = v
  side_ne : ∀ {u v e}, e ∈ star u → e ∈ star v → u ≠ v → side e u ≠ side e v
  side_eq : ∀ {u v e h}, h ∈ star u → h ∈ star v → h ≠ e → side e u = side e v
  connected : ∀ u v, ReflTransGen (fun a b => ∃ h, h ∈ star a ∧ h ∈ star b) u v

namespace SideSystem

variable {W W' Ed : Type*} (S : SideSystem W Ed)

/-- An end of an edge. -/
noncomputable def endOf (e : Ed) : W := (S.exists_mem e).choose

lemma mem_star_endOf (e : Ed) : e ∈ S.star (S.endOf e) := (S.exists_mem e).choose_spec

/-- The side of the edge `h` on which the other edge `e` lies. -/
noncomputable def pos (h e : Ed) : Bool := S.side h (S.endOf e)

/-- The side on which an edge lies is that of either of its ends. -/
lemma pos_eq {h e : Ed} (hne : e ≠ h) {x : W} (hx : e ∈ S.star x) : S.pos h e = S.side h x :=
  S.side_eq (S.mem_star_endOf e) hx hne

/-- On the side of `h` away from `e` the side of `e` is that of the end of `h` there. -/
lemma side_eq_of_ne_pos {h e : Ed} (hne : e ≠ h) {u x : W} (hu : h ∈ S.star u)
    (hpu : S.side h u ≠ S.pos h e) (hx : S.side h x = S.side h u) :
    S.side e x = S.side e u := by
  have key : ∀ x, ReflTransGen (fun a b => ∃ g, g ∈ S.star a ∧ g ∈ S.star b) x u →
      S.side h x = S.side h u → S.side e x = S.side e u := by
    intro x hpath
    induction hpath using ReflTransGen.head_induction_on with
    | refl => exact fun _ => rfl
    | @head a b hab _ ih =>
      intro ha
      obtain ⟨g, hga, hgb⟩ := hab
      by_cases hgh : g = h
      · subst hgh
        by_cases hau : a = u
        · rw [hau]
        · exact absurd ha.symm (S.side_ne hu hga (Ne.symm hau))
      · have hb : S.side h b = S.side h u := (S.side_eq hga hgb hgh).symm.trans ha
        by_cases hge : g = e
        · subst hge
          exact absurd (ha.symm.trans (S.pos_eq hne hga).symm) hpu
        · exact (S.side_eq hga hgb hge).trans (ih hb)
  exact key x (S.connected x u) hx

/-- Beyond an edge at `w` all vertices lie on the side of `w` of an edge that is not beyond it. -/
lemma side_eq_of_beyond {g e : Ed} (hne : e ≠ g) {w x : W} (hw : g ∈ S.star w)
    (hpos : S.pos g e = S.side g w) (hx : S.side g x ≠ S.side g w) :
    S.side e x = S.side e w := by
  obtain ⟨v, hvw, hv⟩ := S.exists_other hw
  have h1 : S.side g v ≠ S.side g w := S.side_ne hv hw hvw
  rw [S.side_eq_of_ne_pos hne hv (by rw [hpos]; exact h1)
    (by revert h1 hx; cases S.side g x <;> cases S.side g v <;> cases S.side g w <;> simp),
    S.side_eq hv hw (Ne.symm hne)]

/-- Every side of every edge is infinite. -/
theorem infinite_side (h : Ed) (a : Bool) : {x | S.side h x = a}.Infinite := by
  have key : ∀ n, ∀ (h : Ed) (u : W), h ∈ S.star u → ∀ hf : {x | S.side h x = S.side h u}.Finite,
      hf.toFinset.card = n → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro h u hu hf hn
      obtain ⟨h', hh', hne⟩ := Finset.exists_mem_ne
        (s := S.star u) (by rw [S.card_star]; omega) h
      obtain ⟨v, hvu, hv⟩ := S.exists_other hh'
      have h1 : S.side h' v ≠ S.side h' u := S.side_ne hv hh' hvu
      have hsub : {x | S.side h' x = S.side h' v} ⊆ {x | S.side h x = S.side h u} := fun x hx =>
        S.side_eq_of_beyond hne.symm hh' (S.pos_eq hne.symm hu) (by
          rw [show S.side h' x = S.side h' v from hx]; exact h1)
      refine ih _ ?_ h' v hv (hf.subset hsub) rfl
      rw [← hn]
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset
        (Set.Finite.toFinset_subset_toFinset.2 hsub) |>.2 ⟨u, ?_, ?_⟩)
      · simp
      · simpa using h1.symm
  intro hf
  obtain ⟨v, hvu, hv⟩ := S.exists_other (S.mem_star_endOf h)
  have h1 := S.side_ne hv (S.mem_star_endOf h) hvu
  rcases eq_or_ne (S.side h v) a with hva | hva
  · subst hva
    exact key _ h v hv hf rfl
  · obtain rfl : S.side h (S.endOf h) = a := by
      revert h1 hva; cases S.side h v <;> cases S.side h (S.endOf h) <;> cases a <;> simp
    exact key _ h _ (S.mem_star_endOf h) hf rfl

/-- An edge lies beyond at most one edge at a vertex. -/
lemma eq_of_pos_ne {e g₁ g₂ : Ed} {w : W} (hg₁ : g₁ ∈ S.star w) (hg₂ : g₂ ∈ S.star w)
    (h₁ : e = g₁ ∨ S.pos g₁ e ≠ S.side g₁ w) (h₂ : e = g₂ ∨ S.pos g₂ e ≠ S.side g₂ w) :
    g₁ = g₂ := by
  by_contra hne
  rcases eq_or_ne e g₁ with rfl | he₁
  · exact (h₂.resolve_left hne) (S.pos_eq hne hg₁)
  rcases eq_or_ne e g₂ with rfl | he₂
  · exact (h₁.resolve_left he₁) (S.pos_eq he₁ hg₂)
  · exact h₂.resolve_left he₂ (S.side_eq_of_beyond (e := g₂) (Ne.symm hne) hg₁
      (S.pos_eq (Ne.symm hne) hg₂) (h₁.resolve_left he₁))

/-- The vertices with given sides of two edges. -/
def quadrant (e : Ed) (a : Bool) (f : Ed) (b : Bool) : Set W :=
  {x | S.side e x = a ∧ S.side f x = b}

/-- A nonempty intersection of sides of two edges is infinite. -/
theorem infinite_quadrant {e f : Ed} {a b : Bool} (h : (S.quadrant e a f b).Nonempty) :
    (S.quadrant e a f b).Infinite := by
  classical
  obtain ⟨w, rfl, rfl⟩ := h
  obtain ⟨g, hg, hge, hgf⟩ : ∃ g ∈ S.star w, (e ≠ g ∧ S.pos g e = S.side g w) ∧
      (f ≠ g ∧ S.pos g f = S.side g w) := by
    by_contra hcon
    simp only [not_exists, not_and] at hcon
    have hbad : ∀ x : Ed, ((S.star w).filter
        fun g => x = g ∨ S.pos g x ≠ S.side g w).card ≤ 1 := fun x => Finset.card_le_one.2 (by
      intro g₁ h₁ g₂ h₂
      rw [Finset.mem_filter] at h₁ h₂
      exact S.eq_of_pos_ne h₁.1 h₂.1 h₁.2 h₂.2)
    have hsub : S.star w ⊆ (S.star w).filter (fun g => e = g ∨ S.pos g e ≠ S.side g w) ∪
        (S.star w).filter (fun g => f = g ∨ S.pos g f ≠ S.side g w) := fun g hg => by
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases he : e = g ∨ S.pos g e ≠ S.side g w
      · exact .inl ⟨hg, he⟩
      · simp only [not_or, not_not] at he
        exact .inr ⟨hg, or_iff_not_imp_left.2 fun hf => hcon g hg he hf⟩
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have := S.card_star w
    have := hbad e
    have := hbad f
    omega
  obtain ⟨v, hvw, hv⟩ := S.exists_other hg
  have h1 := S.side_ne hv hg hvw
  refine (S.infinite_side g (S.side g v)).mono fun x hx => ?_
  have hxw : S.side g x ≠ S.side g w := by rw [show S.side g x = _ from hx]; exact h1
  exact ⟨S.side_eq_of_beyond hge.1 hg hge.2 hxw, S.side_eq_of_beyond hgf.1 hg hgf.2 hxw⟩

/-- The side of `h` on which `e` lies is the one on which both sides of `e` are infinite. -/
theorem pos_eq_iff {h e : Ed} (hne : e ≠ h) (a : Bool) :
    S.pos h e = a ↔ ∀ b, ¬ (S.quadrant h a e b).Finite := by
  constructor
  · rintro rfl b
    refine S.infinite_quadrant ?_
    obtain ⟨v, hve, hv⟩ := S.exists_other (S.mem_star_endOf e)
    have h1 := S.side_ne hv (S.mem_star_endOf e) hve
    rcases eq_or_ne (S.side e v) b with hb | hb
    · exact ⟨v, (S.pos_eq hne hv).symm, hb⟩
    · exact ⟨_, rfl, by
        revert h1 hb; cases S.side e v <;> cases S.side e (S.endOf e) <;> cases b <;> simp⟩
  · intro hab
    by_contra hpa
    obtain ⟨u, hu⟩ : ∃ u, h ∈ S.star u ∧ S.side h u = a := by
      obtain ⟨v, hvh, hv⟩ := S.exists_other (S.mem_star_endOf h)
      have h1 := S.side_ne hv (S.mem_star_endOf h) hvh
      rcases eq_or_ne (S.side h v) a with hb | hb
      · exact ⟨v, hv, hb⟩
      · exact ⟨_, S.mem_star_endOf h, by
          revert h1 hb; cases S.side h v <;> cases S.side h (S.endOf h) <;> cases a <;> simp⟩
    obtain ⟨x, hx₁, hx₂⟩ := Set.Infinite.nonempty (hab (!S.side e u))
    have := S.side_eq_of_ne_pos hne hu.1 (by rw [hu.2]; exact Ne.symm hpa) (hx₁.trans hu.2.symm)
    rw [hx₂] at this
    cases h2 : S.side e u <;> simp [h2] at this

/-- A vertex other than `u` lies beyond some edge at `u`. -/
lemma exists_side_ne {u x : W} (hxu : x ≠ u) : ∃ g ∈ S.star u, S.side g x ≠ S.side g u := by
  have key : ∀ x, ReflTransGen (fun a b => ∃ g, g ∈ S.star a ∧ g ∈ S.star b) u x →
      x = u ∨ ∃ g ∈ S.star u, S.side g x ≠ S.side g u := by
    intro x hpath
    induction hpath with
    | refl => exact .inl rfl
    | @tail a b _ hab ih =>
      obtain ⟨k, hka, hkb⟩ := hab
      by_cases hbu : b = u
      · exact .inl hbu
      rcases ih with rfl | ⟨g, hg, hga⟩
      · exact .inr ⟨k, hka, S.side_ne hkb hka hbu⟩
      · refine .inr ⟨g, hg, ?_⟩
        by_cases hk : k = g
        · subst hk
          have hua : u ≠ a := fun h => hga (by rw [h])
          rcases S.eq_of_mem hg hka hkb hua with h | h
          · exact absurd h hbu
          · rwa [h]
        · rwa [← S.side_eq hka hkb hk]
  exact (key x (S.connected u x)).resolve_left hxu

/-- Two edges share a vertex exactly when every third edge sees them on one side. -/
theorem exists_common_iff {e f : Ed} (hne : e ≠ f) :
    (∃ w, e ∈ S.star w ∧ f ∈ S.star w) ↔ ∀ h, h ≠ e → h ≠ f → S.pos h e = S.pos h f := by
  refine ⟨fun ⟨w, he, hf⟩ h h1 h2 => (S.pos_eq h1.symm he).trans (S.pos_eq h2.symm hf).symm,
    fun hall => ?_⟩
  obtain ⟨u, hu, hus⟩ : ∃ u, e ∈ S.star u ∧ S.side e u = S.pos e f := by
    obtain ⟨v, hve, hv⟩ := S.exists_other (S.mem_star_endOf e)
    have h1 := S.side_ne hv (S.mem_star_endOf e) hve
    rcases eq_or_ne (S.side e v) (S.pos e f) with hb | hb
    · exact ⟨v, hv, hb⟩
    · exact ⟨_, S.mem_star_endOf e, by
        revert h1 hb
        cases S.side e v <;> cases S.side e (S.endOf e) <;> cases S.pos e f <;> simp⟩
  by_contra hcon
  have hfu : f ∉ S.star u := fun h => hcon ⟨u, hu, h⟩
  obtain ⟨g, hg, hgs⟩ := S.exists_side_ne
    (u := u) (x := S.endOf f) fun h => hfu (h ▸ S.mem_star_endOf f)
  have hge : g ≠ e := fun h => hgs (by subst h; exact hus.symm)
  exact hgs (((hall g hge fun h => hfu (h ▸ hg)).symm).trans (S.pos_eq hge.symm hu))

/-- Two different vertices share at most one edge. -/
lemma eq_of_two_common {u v : W} {e f : Ed} (hne : e ≠ f) (h1 : e ∈ S.star u) (h2 : f ∈ S.star u)
    (h3 : e ∈ S.star v) (h4 : f ∈ S.star v) : u = v := by
  by_contra huv
  exact S.side_ne h1 h3 huv (S.side_eq h2 h4 hne.symm)

/-- Three different edges of which any two share a vertex have a common vertex. -/
lemma exists_common_of_pairwise {e f g : Ed} (hef : e ≠ f) (hfg : f ≠ g)
    (h1 : ∃ w, e ∈ S.star w ∧ f ∈ S.star w) (h2 : ∃ w, f ∈ S.star w ∧ g ∈ S.star w)
    (h3 : ∃ w, e ∈ S.star w ∧ g ∈ S.star w) :
    ∃ w, e ∈ S.star w ∧ f ∈ S.star w ∧ g ∈ S.star w := by
  obtain ⟨u, hu1, hu2⟩ := h1
  obtain ⟨v, hv1, hv2⟩ := h2
  obtain ⟨w, hw1, hw2⟩ := h3
  rcases eq_or_ne u v with rfl | huv
  · exact ⟨u, hu1, hu2, hv2⟩
  · exact absurd ((S.side_eq hu1 hw1 hef).trans (S.side_eq hw2 hv2 hfg.symm))
      (S.side_ne hu2 hv1 huv)

/-- Two cubic trees on one set of edges in which the same intersections of two sides are finite
have the same stars. -/
theorem existsUnique_star_eq (S' : SideSystem W' Ed)
    (hfin : ∀ e f a b, e ≠ f → ((S.quadrant e a f b).Finite ↔ (S'.quadrant e a f b).Finite))
    (w : W) : ∃! w', S'.star w' = S.star w := by
  classical
  have hpos : ∀ h e, e ≠ h → S'.pos h e = S.pos h e := fun h e hne =>
    (S'.pos_eq_iff hne _).2 fun b => by
      rw [← hfin h e _ b hne.symm]
      exact (S.pos_eq_iff hne _).1 rfl b
  have hcom : ∀ e f, e ≠ f → e ∈ S.star w → f ∈ S.star w →
      ∃ w', e ∈ S'.star w' ∧ f ∈ S'.star w' := by
    intro e f hne he hf
    refine (S'.exists_common_iff hne).2 fun h h1 h2 => ?_
    rw [hpos h e h1.symm, hpos h f h2.symm]
    exact (S.exists_common_iff hne).1 ⟨w, he, hf⟩ h h1 h2
  obtain ⟨e, f, g, hef, heg, hfg, hstar⟩ := Finset.card_eq_three.1 (S.card_star w)
  have hm : ∀ x, x = e ∨ x = f ∨ x = g → x ∈ S.star w := fun x hx => by simpa [hstar] using hx
  obtain ⟨v, hv1, hv2, hv3⟩ := S'.exists_common_of_pairwise hef hfg
    (hcom e f hef (hm e (.inl rfl)) (hm f (.inr (.inl rfl))))
    (hcom f g hfg (hm f (.inr (.inl rfl))) (hm g (.inr (.inr rfl))))
    (hcom e g heg (hm e (.inl rfl)) (hm g (.inr (.inr rfl))))
  have hv : S'.star v = S.star w := (Finset.eq_of_subset_of_card_le
    (by simp [hstar, Finset.insert_subset_iff, hv1, hv2, hv3])
    (by rw [S'.card_star, S.card_star])).symm
  exact ⟨v, hv, fun v' hv' => S'.eq_of_two_common hef
    (hv' ▸ hm e (.inl rfl)) (hv' ▸ hm f (.inr (.inl rfl))) hv1 hv2⟩

end SideSystem

end Canon
