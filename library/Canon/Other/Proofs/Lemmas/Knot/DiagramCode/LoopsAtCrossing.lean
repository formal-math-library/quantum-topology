import Canon.Other.Proofs.Knot.Diagram.Smoothing
import Canon.Other.Proofs.Lemmas.Knot.StateCircles

/-!
# The loops that a smoothed crossing closes up

Of the circles of smoothed arcs and edges those that stay at one crossing are read off from the
edges at its four slots.

## Main result

* `Canon.UnorientedDiagram.loopsAt_eq`
-/

namespace Canon.UnorientedDiagram

open Finset

variable {D : UnorientedDiagram} {c : Fin D.numCrossings} {b : Bool}

theorem closureUnder_edge_arc_eq {u v : Fin D.numCrossings × Fin 4}
    (h : v ∈ closureUnder D.edge (D.arcPartner b) u) :
    closureUnder D.edge (D.arcPartner b) v = closureUnder D.edge (D.arcPartner b) u := by
  have hg : Function.Injective (D.arcPartner b) :=
    Function.Involutive.injective (D.arcPartner_arcPartner b)
  rw [mem_closureUnder_iff D.edge.injective hg] at h
  ext y
  rw [mem_closureUnder_iff D.edge.injective hg, mem_closureUnder_iff D.edge.injective hg]
  exact ⟨fun e => .trans _ _ _ h e, fun e => .trans _ _ _ (.symm _ _ h) e⟩

theorem closureUnder_edge_arc_subset {u : Fin D.numCrossings × Fin 4}
    {S : Finset (Fin D.numCrossings × Fin 4)} (hu : u ∈ S)
    (hS : ∀ x ∈ S, D.edge x ∈ S ∧ D.arcPartner b x ∈ S) :
    closureUnder D.edge (D.arcPartner b) u ⊆ S := by
  intro y hy
  rw [mem_closureUnder_iff D.edge.injective
    (Function.Involutive.injective (D.arcPartner_arcPartner b))] at hy
  have key : ∀ p q, generatedSetoid D.edge (D.arcPartner b) p q → (p ∈ S ↔ q ∈ S) := by
    intro p q h
    induction h with
    | rel p q h =>
      rcases h with rfl | rfl
      · exact ⟨fun e => (hS p e).1, fun e => D.edge_edge p ▸ (hS _ e).1⟩
      · exact ⟨fun e => (hS p e).2, fun e => D.arcPartner_arcPartner b p ▸ (hS _ e).2⟩
    | refl p => exact Iff.rfl
    | symm p q _ ih => exact ih.symm
    | trans p q r _ _ i₁ i₂ => exact i₁.trans i₂
  exact (key u y hy).1 hu

/-- The loops at a crossing, from the edges at its four slots. -/
theorem loopsAt_eq {u v : Fin D.numCrossings × Fin 4} (hu : u.1 = c) (hv : v.1 = c) (h : v ≠ u)
    (h' : v ≠ D.arcPartner b u) :
    D.loopsAt c b =
      if (if D.edge u = D.arcPartner b u then 1 else 0) +
          (if D.edge v = D.arcPartner b v then 1 else 0) = 0 ∧
        ∀ x : Fin D.numCrossings × Fin 4, x.1 = c → (D.edge x).1 = c then 1
      else (if D.edge u = D.arcPartner b u then 1 else 0) +
        (if D.edge v = D.arcPartner b v then 1 else 0) := by
  set g := D.arcPartner b
  set cl := closureUnder D.edge g
  have hg : Function.Injective g := Function.Involutive.injective (D.arcPartner_arcPartner b)
  have hgg : ∀ x, g (g x) = x := D.arcPartner_arcPartner b
  have hmem : ∀ x y, y ∈ cl x ↔ generatedSetoid D.edge g x y := fun x y =>
    mem_closureUnder_iff D.edge.injective hg
  have hself : ∀ x, x ∈ cl x := fun x => (hmem x x).2 (.refl x)
  have hcases : ∀ x, x.1 = c → x = u ∨ x = g u ∨ x = v ∨ x = g v := fun x hx =>
    D.eq_of_fst_eq b (hv.trans hu.symm) (hx.trans hu.symm) h h'
  have hcl : ∀ x, x.1 = c → cl x = cl u ∨ cl x = cl v := by
    intro x hx
    rcases hcases x hx with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl (closureUnder_edge_arc_eq ((hmem _ _).2 (.rel _ _ (Or.inr rfl))))
    · exact Or.inr rfl
    · exact Or.inr (closureUnder_edge_arc_eq ((hmem _ _).2 (.rel _ _ (Or.inr rfl))))
  let Q : Finset (Fin D.numCrossings × Fin 4) → Prop := fun S => ∀ x ∈ S, x.1 = c
  have hset : (univ.image cl).filter Q = ({cl u, cl v} : Finset _).filter Q := by
    ext S
    simp only [mem_filter, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨x, rfl⟩, hQ⟩; exact ⟨hcl x (hQ x (hself x)), hQ⟩
    · rintro ⟨rfl | rfl, hQ⟩ <;> exact ⟨⟨_, rfl⟩, hQ⟩
  have hpair : ∀ w, w.1 = c → D.edge w = g w → cl w ⊆ {w, g w} := by
    intro w _ he
    refine closureUnder_edge_arc_subset (mem_insert_self _ _) fun x hx => ?_
    simp only [mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact ⟨Or.inr he, Or.inr rfl⟩
    · exact ⟨Or.inl (by rw [← he, D.edge_edge]), Or.inl (hgg w)⟩
  have hQpair : ∀ w, w.1 = c → D.edge w = g w → Q (cl w) := by
    intro w hw he x hx
    have := hpair w hw he hx
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    exacts [hw, hw]
  have hcount : D.loopsAt c b = (({cl u, cl v} : Finset _).filter Q).card := by
    rw [← hset]; rfl
  rw [hcount]
  have hout : ∀ w w', w.1 = c → w'.1 = c → w' ≠ w → w' ≠ g w → D.edge w = g w → D.edge w' ≠ g w' →
      ¬ Q (cl w') := by
    intro w w' hw hw' hne hne' he he' hQ
    have hx := hQ _ ((hmem w' _).2 (.rel _ _ (Or.inl rfl)))
    rcases D.eq_of_fst_eq b (hw'.trans hw.symm) (hx.trans hw.symm) hne hne' with e | e | e | e
    · exact hne' (by rw [← D.edge_edge w', e, he])
    · exact hne (D.edge.injective (e.trans he.symm))
    · exact D.edge_ne _ e
    · exact he' e
  by_cases hP : D.edge u = g u <;> by_cases hR : D.edge v = g v <;>
    simp only [hP, hR, if_true, if_false, Nat.add_eq_zero_iff, one_ne_zero, false_and, and_false,
      and_self, true_and]
  · have hne : cl u ≠ cl v := fun e => by
      have := hpair u hu hP (e ▸ hself v)
      simp only [mem_insert, mem_singleton] at this
      exact this.elim h h'
    rw [filter_true_of_mem (by
      simp only [mem_insert, mem_singleton]; rintro S (rfl | rfl)
      exacts [hQpair u hu hP, hQpair v hv hR]), card_pair hne]
  · rw [filter_insert, if_pos (hQpair u hu hP), filter_singleton,
      if_neg (hout u v hu hv h h' hP hR)]
    rfl
  · have := hout v u hv hu h.symm (fun e => h' (by rw [e, hgg])) hR hP
    rw [filter_insert, if_neg this, filter_singleton, if_pos (hQpair v hv hR), card_singleton]
  · by_cases hall : ∀ x : Fin D.numCrossings × Fin 4, x.1 = c → (D.edge x).1 = c
    · rw [if_pos hall]
      have hQ : ∀ w, w.1 = c → Q (cl w) := by
        intro w hw x hx
        have := closureUnder_edge_arc_subset (S := univ.filter fun y => y.1 = c)
          (mem_filter.2 ⟨mem_univ _, hw⟩) (fun y hy => ⟨mem_filter.2 ⟨mem_univ _,
            hall y (mem_filter.1 hy).2⟩, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2⟩⟩) hx
        exact (mem_filter.1 this).2
      have heq : cl v = cl u := by
        refine closureUnder_edge_arc_eq ((hmem u v).2 ?_)
        rcases hcases _ (hall u hu) with e | e | e | e
        · exact absurd e (D.edge_ne u)
        · exact absurd e hP
        · exact .rel _ _ (Or.inl e)
        · exact .trans _ _ _ (.rel _ _ (Or.inl e)) (.rel _ _ (Or.inr (hgg v)))
      rw [heq, insert_eq_of_mem (mem_singleton_self _), filter_singleton, if_pos (hQ u hu),
        card_singleton]
    · rw [if_neg hall]
      refine card_eq_zero.2 (filter_eq_empty_iff.2 ?_)
      simp only [mem_insert, mem_singleton]
      intro S hS hQ
      refine hall fun x hx => ?_
      obtain ⟨w, hw, hwne, rfl⟩ : ∃ w, w.1 = c ∧ D.edge w ≠ g w ∧ S = cl w := by
        rcases hS with rfl | rfl
        exacts [⟨u, hu, hP, rfl⟩, ⟨v, hv, hR, rfl⟩]
      have he := hQ _ ((hmem w _).2 (.rel _ _ (Or.inl rfl)))
      have hgen : generatedSetoid D.edge g w x := by
        rcases D.eq_of_fst_eq b (he.trans hw.symm) (hx.trans hw.symm) (D.edge_ne w) hwne with
          e | e | e | e <;> rw [e]
        · exact .rel _ _ (Or.inr rfl)
        · exact .rel _ _ (Or.inl rfl)
        · exact .trans _ _ _ (.rel _ _ (Or.inl rfl)) (.rel _ _ (Or.inr rfl))
      exact hQ _ ((hmem w _).2 (.trans _ _ _ hgen (.rel _ _ (Or.inl rfl))))

end Canon.UnorientedDiagram
