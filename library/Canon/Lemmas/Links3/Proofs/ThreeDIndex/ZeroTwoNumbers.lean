import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo
import Canon.Published3.ThreeDIndex.ZeroTwoData

/-!
# The numbers of a 0–2 move with fixed names

The edges and tetrahedra of the two triangulations may have names that show what the move does to
them: the split edge is `none` before the move and the new edge is `none` after it.

* `isZeroTwoData_iff`: the numbers with these names.
* `isZeroTwoData_names`: every 0–2 move gets these names.
-/

namespace Published3.Links.ZeroTwoNumbers

open ThreeDIndex.Moves

/-- The numbers of a 0–2 move in which all edges and tetrahedra keep their names and the new edge
has the first type. -/
theorem isZeroTwoData_iff {ι τ : Type*} [DecidableEq ι] (A : Option ι → τ → Fin 3 → ℤ)
    (A' : Option (ι ⊕ Fin 2) → τ ⊕ Fin 2 → Fin 3 → ℤ) (ω : τ → Fin 3 → ℤ)
    (ω' : τ ⊕ Fin 2 → Fin 3 → ℤ) :
    IsZeroTwoData A A' ω ω' ↔ ∃ D : ZeroTwoData A ω A' ω', D.splitEdge = none ∧
      (∀ x, (D.edge x).map (Sum.map some id) = x.map (Sum.map Subtype.val id)) ∧
      (∀ t, D.tet t = t) ∧ ∀ k, D.newType k = 0 := by
  constructor
  · intro h
    have hx (k x) : A' (some x) (.inr k) (0 + 1) = A' (some x) (.inr (k + 1)) (0 + 2) := by
      fin_cases k
      exacts [(h.exchange₂ _).symm, h.exchange₁ _]
    have hn (k : Fin 2) (j : Fin 3) (hj : j ≠ 0) : A' none (.inr k) j = 0 := by
      fin_cases k
      · exact h.new_row_pillow j hj
      · fin_cases j
        exacts [absurd rfl hj, (h.exchange₁ _).trans (h.new_row_pillow 2 (by decide)),
          (h.exchange₂ _).trans (h.new_row_pillow 1 (by decide))]
    refine ⟨{
      splitEdge := none
      edge := Equiv.optionCongr (Equiv.sumCongr ((Equiv.subtypeEquivRight fun _ =>
        Option.ne_none_iff_isSome).trans (Equiv.optionIsSomeEquiv ι)) (Equiv.refl _))
      tet := Equiv.refl _
      newType := fun _ => 0
      old_edge := ?_
      old_halves := fun t => funext fun j => h.split_row t j
      old_newEdge := fun t => funext fun j => h.new_row t j
      new_newEdge := fun k => funext fun j => ?_
      new_half := fun k l => (h.first k _).trans (by simp)
      new_other := fun k e => (h.first k _).trans (by simp)
      new_exchange := fun k x => hx k _
      turning_old := fun t => funext fun j => h.turning t j
      turning_newType := h.turning_first
      turning_exchange := fun k => ?_ }, rfl, ?_, fun _ => rfl, fun _ => rfl⟩
    · rintro ⟨_ | e, he⟩ t
      · exact absurd rfl he
      · exact funext fun j => h.old_row e t j
    · by_cases hj : j = 0
      · rw [hj, Pi.single_eq_same]
        exact (h.first k none).trans (if_pos (.inl rfl))
      · rw [Pi.single_eq_of_ne hj]
        exact hn k j hj
    · fin_cases k
      exacts [h.turning_exchange₂.symm, h.turning_exchange₁]
    · rintro (_ | ⟨_ | e, he⟩ | i)
      exacts [rfl, absurd rfl he, rfl, rfl]
  · rintro ⟨⟨s, ed, te, nt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, rfl, he, ht, hn⟩
    obtain rfl : te = Equiv.refl _ := Equiv.ext ht
    obtain rfl : nt = fun _ => 0 := funext hn
    have hi : Function.Injective
        (Option.map (Sum.map (some : ι → Option ι) (id : Fin 2 → Fin 2))) :=
      Option.map_injective (Sum.map_injective.2 ⟨Option.some_injective _, Function.injective_id⟩)
    have e0 : ed none = none := hi (he none)
    have e1 (e : ι) : ed (some (.inl ⟨some e, nofun⟩)) = some (.inl e) := hi (he _)
    have e2 (i : Fin 2) : ed (some (.inr i)) = some (.inr i) := hi (he _)
    have hx (x) : A' x (.inr 1) 1 = A' x (.inr 0) 2 ∧ A' x (.inr 1) 2 = A' x (.inr 0) 1 := by
      by_cases hx : x = none
      · have h (k : Fin 2) : A' none (.inr k) = Pi.single 0 1 := e0 ▸ h4 k
        rw [hx, h, h]
        decide
      · obtain ⟨y, rfl⟩ := ed.surjective x
        rcases y with _ | y
        exacts [absurd e0 hx, ⟨h7 1 y, (h7 0 y).symm⟩]
    exact {
      old_row := fun e t j => by simpa [e1] using congrFun (h1 ⟨some e, nofun⟩ t) j
      split_row := fun t j => by simpa [e2] using congrFun (h2 t) j
      new_row := fun t j => by simpa [e0] using congrFun (h3 t) j
      new_row_pillow := fun j hj => by simpa [e0, hj] using congrFun (h4 0) j
      first := fun i x => by
        rcases x with _ | e | l
        · simpa [e0] using congrFun (h4 i) 0
        · simpa [e1] using h6 i ⟨some e, nofun⟩
        · simpa [e2] using h5 i l
      exchange₁ := fun x => (hx x).1
      exchange₂ := fun x => (hx x).2
      turning := fun t j => congrFun (h8 t) j
      turning_first := h9
      turning_exchange₁ := h10 1
      turning_exchange₂ := (h10 0).symm }

/-- The numbers of any 0–2 move, with the names that show what the move does, and with the types of
the new tetrahedra turned so that the new edge has the first one. -/
theorem isZeroTwoData_names {E J E' J' : Type*} {G : E → J → Fin 3 → ℤ} {ω : J → Fin 3 → ℤ}
    {G' : E' → J' → Fin 3 → ℤ} {ω' : J' → Fin 3 → ℤ} (D : ZeroTwoData G ω G' ω')
    [DecidableEq {e // e ≠ D.splitEdge}] :
    IsZeroTwoData (fun x => G (x.elim D.splitEdge Subtype.val))
      (fun x t i => G' (D.edge x) (D.tet t) (t.elim (fun _ => 0) D.newType + i)) ω
      fun t i => ω' (D.tet t) (t.elim (fun _ => 0) D.newType + i) := by
  have h (k j) : G' (D.edge none) (D.tet (.inr k)) (D.newType k + j) = if j = 0 then 1 else 0 := by
    rw [D.new_newEdge, Pi.single_apply]
    exact if_congr (add_eq_left) rfl rfl
  exact {
    old_row := fun e t j => by simp [D.old_edge]
    split_row := fun t j => by simpa using congrFun (D.old_halves t) j
    new_row := fun t j => by simp [D.old_newEdge]
    new_row_pillow := fun j hj => (h 0 j).trans (if_neg hj)
    first := fun i x => by
      rcases x with _ | e | l
      · simpa using h i 0
      · simpa using D.new_other i e
      · simpa using D.new_half i l
    exchange₁ := fun x => by
      rcases x with _ | x
      exacts [(h 1 1).trans (h 0 2).symm, D.new_exchange 1 x]
    exchange₂ := fun x => by
      rcases x with _ | x
      exacts [(h 1 2).trans (h 0 1).symm, (D.new_exchange 0 x).symm]
    turning := fun t j => by simp [D.turning_old]
    turning_first := fun i => by simpa using D.turning_newType i
    turning_exchange₁ := D.turning_exchange 1
    turning_exchange₂ := (D.turning_exchange 0).symm }

end Published3.Links.ZeroTwoNumbers
