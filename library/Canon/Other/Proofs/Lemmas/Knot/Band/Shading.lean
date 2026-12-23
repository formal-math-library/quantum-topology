import Canon.Other.Proofs.Knot.Diagram.MorseMove
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Checkerboard
import Canon.Other.Proofs.Lemmas.Knot.Slots

/-!
# A band between planar diagrams has one shading at both ends

If a saddle move along a band between two edges leads from a planar diagram to a planar diagram,
some checkerboard shading gives the two edges the same shade on their left. The pieces left when
the two edges are cut either hold one edge each, or the shadings of the two diagrams differ by a
constant on each piece, which forces the shades to agree.
-/

namespace Canon.LinkDiagram

variable {D : LinkDiagram}

theorem edge_saddle_betweenEdges {x u : Fin D.numCrossings × Fin 4}
    (hx : D.isOutgoing x = true) (hu : D.isOutgoing u = true) (ne : x ≠ u) (h : D.CanBand x u) :
    (D.saddle (.betweenEdges x u hx hu ne h)).edge x = D.edge u ∧
      (D.saddle (.betweenEdges x u hx hu ne h)).edge u = D.edge x ∧
      ∀ z, z ≠ x → z ≠ u → z ≠ D.edge x → z ≠ D.edge u →
        (D.saddle (.betweenEdges x u hx hu ne h)).edge z = D.edge z := by
  have hne : ∀ v w, D.isOutgoing v = true → D.isOutgoing w = true → D.edge v ≠ w :=
    fun v w hv hw h => by
      have h' : D.isOutgoing (D.edge v) = !D.isOutgoing v := D.edge_outgoing v
      simp [h, hv, hw] at h'
  refine ⟨?_, ?_, fun z h₁ h₂ h₃ h₄ => ?_⟩
  · show Equiv.swap x u (Equiv.swap (D.edge x) (D.edge u) (D.edge x)) = D.edge u
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (hne u x hu hx) (hne u u hu hu)]
  · show Equiv.swap x u (Equiv.swap (D.edge x) (D.edge u) (D.edge u)) = D.edge x
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (hne x x hx hx) (hne x u hx hu)]
  · show Equiv.swap x u (Equiv.swap (D.edge x) (D.edge u) (D.edge z)) = D.edge z
    rw [Equiv.swap_apply_of_ne_of_ne (D.edge.injective.ne h₁) (D.edge.injective.ne h₂),
      Equiv.swap_apply_of_ne_of_ne (fun h => h₃ (by rw [← h, D.edge_edge]))
        fun h => h₄ (by rw [← h, D.edge_edge])]

/-- A band between two edges of planar diagrams has the same shade at both ends. -/
theorem exists_shading_band {x u : Fin D.numCrossings × Fin 4} (hx : D.isOutgoing x = true)
    (hu : D.isOutgoing u = true) (ne : x ≠ u) (h : D.CanBand x u) (hD : D.IsPlanar)
    (hD' : (D.saddle (.betweenEdges x u hx hu ne h)).IsPlanar) :
    ∃ S : D.Shading, S.shaded x = S.shaded u := by
  classical
  obtain ⟨S⟩ := hD.nonempty_shading
  obtain ⟨S'⟩ := hD'.nonempty_shading
  by_cases hS : S.shaded x = S.shaded u
  · exact ⟨S, hS⟩
  obtain ⟨hex, heu, heq⟩ := edge_saddle_betweenEdges hx hu ne h
  let cut : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 := fun z =>
    if z = x ∨ z = u ∨ z = D.edge x ∨ z = D.edge u then z else D.edge z
  let K := generatedSetoid cut D.turn
  let d := fun z : Fin D.numCrossings × Fin 4 => S.shaded z ^^ S'.shaded z
  have hd : K ≤ Setoid.ker d := by
    refine Setoid.eqvGen_le ?_
    rintro z _ (rfl | rfl)
    · show d z = d (cut z)
      by_cases hz : z = x ∨ z = u ∨ z = D.edge x ∨ z = D.edge u
      · simp only [cut, if_pos hz]
      · simp only [cut, if_neg hz]
        simp only [not_or] at hz
        have h' := S'.shaded_edge z
        erw [heq z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2] at h'
        have h := S.shaded_edge z
        simp only [d, h, h']
        cases S.shaded z <;> cases S'.shaded z <;> rfl
    · show d z = d (D.turn z)
      have h := S.shaded_turn z
      have h' : S'.shaded (D.turn z) = !S'.shaded z := S'.shaded_turn z
      simp only [d, h, h']
      cases S.shaded z <;> cases S'.shaded z <;> rfl
  have hcut : ∀ z, K z (cut z) := fun z => .rel _ _ (Or.inl rfl)
  have hturn : ∀ z, K z (D.turn z) := fun z => .rel _ _ (Or.inr rfl)
  -- the piece of `x` holds an incoming end of one of the two edges
  have hin : K x (D.edge x) ∨ K x (D.edge u) := by
    by_contra hnot
    rw [not_or] at hnot
    let C := Finset.univ.filter fun z => K x z
    have hle : (C.filter fun z => D.isOutgoing z = false).card ≤
        ((C.filter fun z => D.isOutgoing z = true).erase x).card := by
      refine Finset.card_le_card_of_injOn D.edge (fun z hz => ?_) D.edge.injective.injOn
      simp only [Finset.coe_filter, Finset.mem_filter, C, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hz
      have hout : D.isOutgoing (D.edge z) = true :=
        (D.edge_outgoing z).trans (congrArg not hz.2)
      have hz' : ¬ (z = x ∨ z = u ∨ z = D.edge x ∨ z = D.edge u) := by
        rintro (rfl | rfl | rfl | rfl)
        exacts [by simp [hx] at hz, by simp [hu] at hz, hnot.1 hz.1, hnot.2 hz.1]
      have hK : K x (D.edge z) := K.trans hz.1 (by simpa [cut, hz'] using hcut z)
      simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Finset.mem_filter, C,
        Finset.mem_univ, true_and, Set.mem_singleton_iff]
      refine ⟨⟨hK, hout⟩, fun h => hnot.1 ?_⟩
      rw [show D.edge x = z by rw [← h, D.edge_edge]]
      exact hz.1
    have heven : (C.filter fun z => D.isOutgoing z = true).card ≤
        (C.filter fun z => D.isOutgoing z = false).card := by
      refine Finset.card_le_card_of_injOn (fun z => (z.1, z.2 + 2)) (fun z hz => ?_)
        fun a _ b _ h => by simpa [Prod.ext_iff] using h
      simp only [Finset.coe_filter, C, Finset.mem_univ, true_and, Finset.mem_filter,
        Set.mem_ofPred_eq] at hz ⊢
      refine ⟨K.trans hz.1 (K.trans (hturn z) ?_), by
        rw [show (z.1, z.2 + 2) = D.opposite z from rfl, isOutgoing_opposite, hz.2]; rfl⟩
      have := hturn (D.turn z)
      simpa [UnorientedDiagram.turn, add_assoc] using this
    have hxC : x ∈ C.filter fun z => D.isOutgoing z = true := by
      simp [C, hx]
    rw [Finset.card_erase_of_mem hxC] at hle
    have := Finset.card_pos.2 ⟨x, hxC⟩
    omega
  have hSx := S.shaded_edge x
  have hSu := S.shaded_edge u
  have hS'x : S'.shaded (D.edge u) = !S'.shaded x := hex ▸ S'.shaded_edge x
  have hS'u : S'.shaded (D.edge x) = !S'.shaded u := heu ▸ S'.shaded_edge u
  have key : ∀ a b c c', (a ^^ c) = ((!b) ^^ c') → c' = (!c) → a = b := by decide
  by_cases hA : K x (D.edge u)
  · exact absurd (key (S.shaded x) _ (S'.shaded x) _ (by rw [← hSu]; exact hd hA) hS'x) hS
  have hB : K x (D.edge x) := hin.resolve_right hA
  have hxu : ¬ K x u := fun h => by
    have h₁ : d u = d x := (hd h).symm
    have h₂ : d x = d (D.edge x) := hd hB
    exact hS (key (S.shaded u) _ (S'.shaded u) _ (by rw [← hSx]; exact h₁.trans h₂) hS'u).symm
  refine ⟨⟨fun z => if K x z then !S.shaded z else S.shaded z, fun z => ?_, fun z => ?_⟩, ?_⟩
  · have hiff : K x (D.edge z) ↔ K x z := by
      by_cases hz : z = x ∨ z = u ∨ z = D.edge x ∨ z = D.edge u
      · rcases hz with rfl | rfl | rfl | rfl
        · exact iff_of_true hB (K.refl _)
        · exact iff_of_false hA hxu
        · rw [D.edge_edge]; exact iff_of_true (K.refl _) hB
        · rw [D.edge_edge]; exact iff_of_false hxu hA
      · have h := hcut z
        simp only [cut, if_neg hz] at h
        exact ⟨fun h' => K.trans h' (K.symm h), fun h' => K.trans h' h⟩
    simp only [S.shaded_edge, hiff]
    split_ifs <;> rfl
  · have hiff : K x (D.turn z) ↔ K x z :=
      ⟨fun h' => K.trans h' (K.symm (hturn z)), fun h' => K.trans h' (hturn z)⟩
    simp only [S.shaded_turn, hiff]
    split_ifs <;> rfl
  · simp only [if_pos (K.refl x), if_neg hxu]
    cases hxs : S.shaded x <;> cases hus : S.shaded u <;> simp_all

end Canon.LinkDiagram
