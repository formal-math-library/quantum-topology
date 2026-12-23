import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Erased

/-!
# Free circles left by the second move

The circles that a bigon leaves behind when it is taken out, read on the edges at its four outer
slots.
-/

namespace Canon.UnorientedDiagram

variable {D : UnorientedDiagram} {c d : Fin D.numCrossings} {s t : Fin 4}

theorem IsBigon.edge_corner (hb : D.IsBigon c d s t) :
    D.edge (c, s) = (d, t) ∧ D.edge (c, s + 3) = (d, t + 1) ∧ D.edge (d, t) = (c, s) ∧
      D.edge (d, t + 1) = (c, s + 3) := by
  obtain ⟨-, h₁, h₂, -⟩ := hb
  exact ⟨h₁, h₂, (congrArg D.edge h₁).symm.trans (D.edge_edge _),
    (congrArg D.edge h₂).symm.trans (D.edge_edge _)⟩

/-- An edge at an outer slot of a bigon leads to another outer slot or away from the bigon. -/
theorem IsBigon.edge_outer (hb : D.IsBigon c d s t) {z : Fin D.numCrossings × Fin 4}
    (hz : z = (c, s + 1) ∨ z = (d, t + 3) ∨ z = (d, t + 2) ∨ z = (c, s + 2)) :
    D.edge z = (c, s + 1) ∨ D.edge z = (d, t + 3) ∨ D.edge z = (d, t + 2) ∨
      D.edge z = (c, s + 2) ∨ (D.edge z).1 ∉ ({c, d} : Finset _) := by
  have cases4 : ∀ i j : Fin 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by decide
  have ne4 : ∀ i : Fin 4, i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 3 ≠ i ∧ i + 2 ≠ i + 1 ∧ i + 3 ≠ i + 1 ∧
      i + 3 ≠ i + 2 := by decide
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := ne4 s
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := ne4 t
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hb.edge_corner
  have hcd := hb.1
  have back : ∀ {x y}, D.edge x = y → D.edge z = x → z = y := fun {x y} hx hzx => by
    rw [← hx, ← hzx, D.edge_edge]
  by_contra h
  simp only [not_or, Finset.mem_insert, Finset.mem_singleton] at h
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := h
  obtain ⟨x, hx⟩ : ∃ x, D.edge z = x := ⟨_, rfl⟩
  obtain ⟨f, j⟩ := x
  rw [hx] at e₁ e₂ e₃ e₄ e₅
  rcases (show f = c ∨ f = d by tauto) with e₅ | e₅ <;> subst f
  · rcases cases4 s j with h | h | h | h <;> subst j
    · rcases hz with rfl | rfl | rfl | rfl <;>
        simpa [hcd, hcd.symm, b₂, b₃] using back h₁ hx
    · exact e₁ rfl
    · exact e₄ rfl
    · rcases hz with rfl | rfl | rfl | rfl <;>
        simpa [hcd, hcd.symm, b₄, b₅] using back h₂ hx
  · rcases cases4 t j with h | h | h | h <;> subst j
    · rcases hz with rfl | rfl | rfl | rfl <;>
        simpa [hcd, hcd.symm, a₁, a₂] using back h₃ hx
    · rcases hz with rfl | rfl | rfl | rfl <;>
        simpa [hcd, hcd.symm, a₅, a₆, Ne.symm a₅, Ne.symm a₆] using back h₄ hx
    · exact e₃ rfl
    · exact e₂ rfl

end Canon.UnorientedDiagram

namespace Canon.LinkDiagram

open UnorientedDiagram (opposite)
open UnorientedDiagram.IsErasure (iff_of_closed notMem_class_of_closed)

variable {D : LinkDiagram} {κ : Type} [D.Colouring κ] {c d : Fin D.numCrossings} {s t : Fin 4}

/-- The circles lost when a bigon is taken out, with their colours. -/
theorem lostColours_bigon {D' : UnorientedDiagram}
    {e : Fin D'.numCrossings → Fin D.numCrossings} (h : D.IsErasure {c, d} D' e)
    (hb : D.IsBigon c d s t) :
    D.lostColours {c, d} e =
      (if D.edge (c, s + 1) = (d, t + 3) then {D.colour (c, s + 1)} else 0) +
        if (if D.edge (d, t + 2) = (c, s + 1) then D.edge (d, t + 3)
            else if D.edge (d, t + 2) = (d, t + 3) then D.edge (c, s + 1)
            else D.edge (d, t + 2)) = (c, s + 2) then {D.colour (d, t + 2)} else 0 := by
  have cases4 : ∀ i j : Fin 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by decide
  have ne4 : ∀ i : Fin 4, i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 3 ≠ i ∧ i + 2 ≠ i + 1 ∧ i + 3 ≠ i + 1 ∧
      i + 3 ≠ i + 2 := by decide
  have add4 : ∀ i : Fin 4, i + 1 + 2 = i + 3 ∧ i + 3 + 2 = i + 1 ∧ i + 2 + 2 = i := by decide
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := ne4 s
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := ne4 t
  obtain ⟨p₁, p₂, p₃⟩ := add4 s
  obtain ⟨q₁, q₂, q₃⟩ := add4 t
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hb.edge_corner
  have hcd := hb.1
  set S : Finset (Fin D.numCrossings) := {c, d} with hS
  have hedge : ∀ z, D.throughSetoid S z (D.edge z) := fun z => .rel _ _ (Or.inl rfl)
  have hpass : ∀ z : Fin D.numCrossings × Fin 4, z.1 ∈ S → D.throughSetoid S z (D.opposite z) :=
    fun z hz => .rel _ _ (Or.inr (by simp [UnorientedDiagram.passThrough, hz]))
  have hc : c ∈ S := by simp [hS]
  have hd : d ∈ S := by simp [hS]
  have c₀ : D.throughSetoid S (c, s) (c, s + 2) := hpass (c, s) hc
  have c₁ : D.throughSetoid S (c, s + 1) (c, s + 3) := p₁ ▸ hpass (c, s + 1) hc
  have d₀ : D.throughSetoid S (d, t) (d, t + 2) := hpass (d, t) hd
  have d₁ : D.throughSetoid S (d, t + 1) (d, t + 3) := q₁ ▸ hpass (d, t + 1) hd
  have e₀ : D.throughSetoid S (c, s) (d, t) := h₁ ▸ hedge (c, s)
  have e₁ : D.throughSetoid S (c, s + 3) (d, t + 1) := h₂ ▸ hedge (c, s + 3)
  have hP : D.throughSetoid S (d, t + 2) (c, s + 2) :=
    Setoid.trans' _ (Setoid.symm' _ (Setoid.trans' _ e₀ d₀)) c₀
  have hQ : D.throughSetoid S (c, s + 1) (d, t + 3) :=
    Setoid.trans' _ (Setoid.trans' _ c₁ e₁) d₁
  have hall : ∀ x, x.1 ∈ S →
      D.throughSetoid S x (c, s + 1) ∨ D.throughSetoid S x (d, t + 2) := by
    rintro ⟨f, j⟩ hf
    simp only [hS, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · rcases cases4 s j with hj | hj | hj | hj <;> subst j
      · exact Or.inr (Setoid.trans' _ e₀ d₀)
      · exact Or.inl (Setoid.refl' _ _)
      · exact Or.inr (Setoid.symm' _ hP)
      · exact Or.inl (Setoid.symm' _ c₁)
    · rcases cases4 t j with hj | hj | hj | hj <;> subst j
      · exact Or.inr d₀
      · exact Or.inl (Setoid.symm' _ (Setoid.trans' _ c₁ e₁))
      · exact Or.inr (Setoid.refl' _ _)
      · exact Or.inl (Setoid.symm' _ hQ)
  have hkept : ∀ z, (D.edge z).1 ∉ S → ∃ y, D.throughSetoid S z (Prod.map e id y) := fun z hz => by
    obtain ⟨y, hy⟩ := (h.mem_range_map _).2 hz
    exact ⟨y, hy ▸ hedge z⟩
  have reach : ∀ {a b}, D.throughSetoid S a b → (∃ y, D.throughSetoid S b (Prod.map e id y)) →
      ∃ y, D.throughSetoid S a (Prod.map e id y) :=
    fun hab ⟨y, hy⟩ => ⟨y, Setoid.trans' _ hab hy⟩
  -- the slots of the two strands through the bigon, as sets
  let A : Fin D.numCrossings × Fin 4 → Prop :=
    fun z => z = (c, s + 1) ∨ z = (c, s + 3) ∨ z = (d, t + 1) ∨ z = (d, t + 3)
  let B : Fin D.numCrossings × Fin 4 → Prop :=
    fun z => z = (c, s + 2) ∨ z = (c, s) ∨ z = (d, t) ∨ z = (d, t + 2)
  have hAS : ∀ z, A z → z.1 ∈ S := by rintro z (rfl | rfl | rfl | rfl) <;> simp [hS]
  have hBS : ∀ z, B z → z.1 ∈ S := by rintro z (rfl | rfl | rfl | rfl) <;> simp [hS]
  have hAo : ∀ z, A z → A (D.opposite z) := by
    rintro z (rfl | rfl | rfl | rfl) <;> simp [A, opposite, p₁, p₂, q₁, q₂]
  have hBo : ∀ z, B z → B (D.opposite z) := by
    rintro z (rfl | rfl | rfl | rfl) <;> simp [B, opposite, p₃, q₃]
  have swap' : ∀ {x y}, D.edge x = y → D.edge y = x := fun hxy => by rw [← hxy, D.edge_edge]
  have inj : ∀ {x y z}, D.edge x = z → D.edge y = z → x = y := fun hx hy =>
    D.edge.injective (hx.trans hy.symm)
  by_cases hk₂ : D.edge (c, s + 1) = (d, t + 3)
  · have hAe : ∀ z, A z → A (D.edge z) := by
      rintro z (rfl | rfl | rfl | rfl) <;> simp [A, hk₂, h₂, h₄, swap' hk₂]
    have n₁ : D.edge (d, t + 2) ≠ (c, s + 1) := fun hh => b₆ (by simpa using (inj (swap' hk₂) hh))
    have n₂ : D.edge (d, t + 2) ≠ (d, t + 3) := fun hh => by
      simpa [hcd] using inj hk₂ hh
    rw [if_pos hk₂, if_neg n₁, if_neg n₂]
    by_cases hk₁ : D.edge (d, t + 2) = (c, s + 2)
    · rw [if_pos hk₁]
      have hBe : ∀ z, B z → B (D.edge z) := by
        rintro z (rfl | rfl | rfl | rfl) <;> simp [B, hk₁, h₁, h₃, swap' hk₁]
      refine lostColours_eq_pair h (x₀ := (c, s + 1)) (x₁ := (d, t + 2)) (fun hr => ?_)
        (notMem_class_of_closed h A hAS hAe hAo (Or.inl rfl))
        (notMem_class_of_closed h B hBS hBe hBo (Or.inr (Or.inr (Or.inr rfl)))) hall
      have := (iff_of_closed A hAe hAo hr).1 (Or.inl rfl)
      simp [A, hcd.symm, b₄, Ne.symm b₆] at this
    · rw [if_neg hk₁, add_zero]
      refine lostColours_eq_singleton h (x₀ := (c, s + 1))
        (notMem_class_of_closed h A hAS hAe hAo (Or.inl rfl)) fun x hx => ?_
      refine (hall x hx).imp_right fun hx' => reach hx' (hkept _ ?_)
      rcases hb.edge_outer (z := (d, t + 2)) (Or.inr (Or.inr (Or.inl rfl))) with
        hh | hh | hh | hh | hh
      exacts [absurd hh n₁, absurd hh n₂, absurd hh (D.edge_ne _), absurd hh hk₁, hh]
  rw [if_neg hk₂, zero_add]
  have m₁ : D.edge (c, s + 1) ≠ (c, s + 1) := D.edge_ne _
  by_cases hk₁ : D.edge (d, t + 2) = (c, s + 2)
  · have n₁ : D.edge (d, t + 2) ≠ (c, s + 1) := by simp [hk₁, a₄]
    have n₂ : D.edge (d, t + 2) ≠ (d, t + 3) := by simp [hk₁, hcd]
    rw [if_neg n₁, if_neg n₂, if_pos hk₁]
    have hBe : ∀ z, B z → B (D.edge z) := by
      rintro z (rfl | rfl | rfl | rfl) <;> simp [B, hk₁, h₁, h₃, swap' hk₁]
    refine lostColours_eq_singleton h (x₀ := (d, t + 2))
      (notMem_class_of_closed h B hBS hBe hBo (Or.inr (Or.inr (Or.inr rfl)))) fun x hx => ?_
    refine (hall x hx).symm.imp_right fun hx' => reach hx' (hkept _ ?_)
    rcases hb.edge_outer (z := (c, s + 1)) (Or.inl rfl) with hh | hh | hh | hh | hh
    · exact absurd hh m₁
    · exact absurd hh hk₂
    · exact absurd ((swap' hh).symm.trans hk₁) (by simp [Ne.symm a₄])
    · exact absurd (inj hh hk₁) (by simp [hcd])
    · exact hh
  by_cases g₁ : D.edge (d, t + 2) = (c, s + 1)
  · rw [if_pos g₁]
    by_cases g₂ : D.edge (d, t + 3) = (c, s + 2)
    · rw [if_pos g₂, show D.colour (d, t + 2) = D.colour (c, s + 1) from
        D.colour_eq_of_through S (g₁ ▸ hedge (d, t + 2))]
      refine lostColours_eq_singleton h (x₀ := (c, s + 1))
        (notMem_class_of_closed h (fun z => A z ∨ B z) (fun z hz => hz.elim (hAS z) (hBS z)) ?_
          (fun z hz => hz.imp (hAo z) (hBo z)) (Or.inl (Or.inl rfl))) fun x hx => ?_
      · rintro z ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) <;>
          simp [A, B, h₁, h₂, h₃, h₄, g₁, g₂, swap' g₁, swap' g₂]
      · exact Or.inl ((hall x hx).elim _root_.id
          fun hx' => Setoid.trans' _ hx' (g₁ ▸ hedge (d, t + 2)))
    · rw [if_neg g₂]
      have hout : ∃ y, D.throughSetoid S (d, t + 3) (Prod.map e id y) := hkept _ <| by
        rcases hb.edge_outer (z := (d, t + 3)) (Or.inr (Or.inl rfl)) with hh | hh | hh | hh | hh
        · exact absurd (swap' hh) hk₂
        · exact absurd hh (D.edge_ne _)
        · exact absurd ((swap' hh).symm.trans g₁) (by simp [hcd.symm])
        · exact absurd hh g₂
        · exact hh
      exact lostColours_eq_zero h fun x hx => (hall x hx).elim
        (fun hx' => reach (Setoid.trans' _ hx' hQ) hout)
        fun hx' => reach (Setoid.trans' _ (Setoid.trans' _ hx' (g₁ ▸ hedge (d, t + 2))) hQ) hout
  rw [if_neg g₁]
  by_cases g₂ : D.edge (d, t + 2) = (d, t + 3)
  · rw [if_pos g₂]
    by_cases g₃ : D.edge (c, s + 1) = (c, s + 2)
    · rw [if_pos g₃, show D.colour (d, t + 2) = D.colour (c, s + 1) from
        D.colour_eq_of_through S
          (Setoid.trans' _ (g₂ ▸ hedge (d, t + 2)) (Setoid.symm' _ hQ))]
      refine lostColours_eq_singleton h (x₀ := (c, s + 1))
        (notMem_class_of_closed h (fun z => A z ∨ B z) (fun z hz => hz.elim (hAS z) (hBS z)) ?_
          (fun z hz => hz.imp (hAo z) (hBo z)) (Or.inl (Or.inl rfl))) fun x hx => ?_
      · rintro z ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) <;>
          simp [A, B, h₁, h₂, h₃, h₄, g₂, g₃, swap' g₂, swap' g₃]
      · exact Or.inl ((hall x hx).elim _root_.id fun hx' =>
          Setoid.trans' _ hx' (Setoid.trans' _ (g₂ ▸ hedge (d, t + 2)) (Setoid.symm' _ hQ)))
    · rw [if_neg g₃]
      have hout : ∃ y, D.throughSetoid S (c, s + 1) (Prod.map e id y) := hkept _ <| by
        rcases hb.edge_outer (z := (c, s + 1)) (Or.inl rfl) with hh | hh | hh | hh | hh
        · exact absurd hh m₁
        · exact absurd hh hk₂
        · exact absurd (swap' hh) g₁
        · exact absurd hh g₃
        · exact hh
      exact lostColours_eq_zero h fun x hx => (hall x hx).elim
        (fun hx' => reach hx' hout) fun hx' => reach
          (Setoid.trans' _ hx' (Setoid.trans' _ (g₂ ▸ hedge (d, t + 2)) (Setoid.symm' _ hQ))) hout
  rw [if_neg g₂, if_neg hk₁]
  have hout : ∃ y, D.throughSetoid S (d, t + 2) (Prod.map e id y) := hkept _ <| by
    rcases hb.edge_outer (z := (d, t + 2)) (Or.inr (Or.inr (Or.inl rfl))) with
      hh | hh | hh | hh | hh
    exacts [absurd hh g₁, absurd hh g₂, absurd hh (D.edge_ne _), absurd hh hk₁, hh]
  have hout' : ∃ y, D.throughSetoid S (c, s + 1) (Prod.map e id y) := by
    rcases hb.edge_outer (z := (c, s + 1)) (Or.inl rfl) with hh | hh | hh | hh | hh
    · exact absurd hh m₁
    · exact absurd hh hk₂
    · exact absurd (swap' hh) g₁
    · exact reach (hh ▸ hedge (c, s + 1)) (reach (Setoid.symm' _ hP) hout)
    · exact hkept _ hh
  exact lostColours_eq_zero h fun x hx =>
    (hall x hx).elim (fun hx' => reach hx' hout') fun hx' => reach hx' hout

end Canon.LinkDiagram
