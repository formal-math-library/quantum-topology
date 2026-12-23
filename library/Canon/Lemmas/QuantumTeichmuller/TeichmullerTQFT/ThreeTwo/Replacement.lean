/-
Three tetrahedra around an edge are replaced by two.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.ThreeTwo.Along

/-!
# The replacement in a 3-2 move

Three tetrahedra of a shaped triangulation that are glued as the tetrahedra of five ordered points
around an edge can be replaced by the two others if the edge is balanced.

## Main results

* `QuantumTeichmuller.exists_isThreeTwoMoveAlong_of_glue`
-/

open TuraevViro
open scoped Real

noncomputable section

namespace QuantumTeichmuller

open OrderedTriangulation

variable {X : OrderedTriangulation}

/-- The common side of two of the five tetrahedra has opposite signs in them, up to the signs of
the tetrahedra. -/
theorem sign_sidePos : ∀ {a b : Fin 5} {k l : Fin 4}, a.succAbove k = b → b.succAbove l = a →
    (-1 : ℤˣ) ^ (l : ℕ) * (-1) ^ (b : ℕ) = -((-1) ^ (k : ℕ) * (-1) ^ (a : ℕ)) := by
  decide

/-- **Three tetrahedra around an edge can be replaced by two**: if three tetrahedra of a shaped
triangulation are glued as those of five ordered points that omit the points other than `p` and
`q`, and the angles at the edge `pq` have the sum `2π`, there is a 3-2 move along this edge. -/
theorem exists_isThreeTwoMoveAlong_of_glue (α : X.Shape) (ℓ : ℝ) {p q : Fin 5} (hpq : p < q)
    {Rest : Type} (u : {r : Fin 5 // r ≠ p ∧ r ≠ q} ⊕ Rest ≃ X.Tet)
    (hg : ∀ (r r' : {r : Fin 5 // r ≠ p ∧ r ≠ q}) (k l : Fin 4), r.1.succAbove k = r'.1 →
      r'.1.succAbove l = r.1 → X.partner (u (.inl r), k) = (u (.inl r'), l))
    (h2π : ∑ r, fiveAngle r.1 p q (α.angle (u (.inl r))) = 2 * π)
    {r₀ : {r : Fin 5 // r ≠ p ∧ r ≠ q}} {s₀ : TetEdge}
    (hs₀ : s₀.1.image r₀.1.succAbove = {p, q}) :
    ∃ (Y : OrderedTriangulation) (β : Y.Shape) (ℓ' : ℝ) (B : X.BoundaryFace ≃ Y.BoundaryFace),
      α.IsThreeTwoMoveAlong (X.edge (u (.inl r₀)) s₀) β ℓ ℓ' B := by
  classical
  let V := {a : Fin 5 // a = p ∨ a = q} ⊕ Rest
  let M : X.Tet × Fin 4 → V × Fin 4 → Prop := fun s y =>
    (∃ (r : {r : Fin 5 // r ≠ p ∧ r ≠ q}) (a : {a : Fin 5 // a = p ∨ a = q}) (k l : Fin 4),
      r.1.succAbove k = a.1 ∧ a.1.succAbove l = r.1 ∧ s = (u (.inl r), k) ∧ y = (.inl a, l)) ∨
    ∃ (o : Rest) (i : Fin 4), s = (u (.inr o), i) ∧ y = (.inr o, i)
  -- the signs of the two tetrahedra
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, ∀ r, X.sign (u (.inl r)) = -σ * (-1) ^ (r.1 : ℕ) := by
    refine ⟨-(X.sign (u (.inl r₀)) * (-1) ^ (r₀.1 : ℕ)), fun r => ?_⟩
    rcases eq_or_ne r₀ r with rfl | hne
    · have key : ∀ A B : ℤˣ, A = - -(A * B) * B := by decide
      exact key _ _
    · have hne' : r₀.1 ≠ r.1 := fun e => hne (Subtype.ext e)
      have hk := succAbove_sidePos hne'
      have hl := succAbove_sidePos hne'.symm
      have h1 := X.sign_partner (u (.inl r₀), sidePos r₀.1 r.1)
      rw [hg _ _ _ _ hk hl] at h1
      have key : ∀ A B s t e f : ℤˣ, A * s = -(B * t) → A * e = -(B * f) →
          s = - -(t * f) * e := by decide
      exact key _ _ _ _ _ _ (h1 (by simp [hne.symm])) (sign_sidePos hk hl)
  have hM : ∀ {s s' y y'}, M s y → M s' y' → (s = s' ↔ y = y') := by
    rintro _ _ _ _ (⟨r, a, k, l, hk, hl, rfl, rfl⟩ | ⟨o, i, rfl, rfl⟩)
      (⟨r', a', k', l', hk', hl', rfl, rfl⟩ | ⟨o', i', rfl, rfl⟩)
    · constructor
      · intro h
        obtain ⟨h1, rfl⟩ := Prod.mk.inj h
        obtain rfl := Sum.inl_injective (u.injective h1)
        obtain rfl : a = a' := Subtype.ext (hk.symm.trans hk')
        rw [Fin.succAbove_right_injective (hl.trans hl'.symm)]
      · intro h
        obtain ⟨h1, rfl⟩ := Prod.mk.inj h
        obtain rfl := Sum.inl_injective h1
        obtain rfl : r = r' := Subtype.ext (hl.symm.trans hl')
        rw [Fin.succAbove_right_injective (hk.trans hk'.symm)]
    · exact iff_of_false (fun h => by simp at h) fun h => by cases (Prod.mk.inj h).1
    · exact iff_of_false (fun h => by simp at h) fun h => by cases (Prod.mk.inj h).1
    · constructor
      · intro h
        obtain ⟨h1, rfl⟩ := Prod.mk.inj h
        rw [Sum.inr_injective (u.injective h1)]
      · intro h
        obtain ⟨h1, rfl⟩ := Prod.mk.inj h
        rw [Sum.inr_injective h1]
  -- sides of the three tetrahedra that do not correspond to one of the two are inner
  have hX : ∀ s, (∃ y, M s y) ∨ X.partner s ≠ s ∧ ∀ y, ¬M (X.partner s) y := by
    rintro ⟨t, k⟩
    obtain ⟨r | o, rfl⟩ := u.surjective t
    swap
    · exact Or.inl ⟨_, Or.inr ⟨o, k, rfl, rfl⟩⟩
    have hne : r.1.succAbove k ≠ r.1 := Fin.succAbove_ne _ _
    by_cases h : r.1.succAbove k ≠ p ∧ r.1.succAbove k ≠ q
    · right
      rw [hg r ⟨_, h⟩ k _ rfl (succAbove_sidePos hne)]
      refine ⟨fun h1 => hne ?_, ?_⟩
      · exact congrArg Subtype.val (Sum.inl_injective (u.injective (Prod.mk.inj h1).1))
      · rintro _ (⟨r', a, k', l, hk', hl, h1, rfl⟩ | ⟨o, i, h1, rfl⟩)
        · obtain ⟨h2, rfl⟩ := Prod.mk.inj h1
          obtain rfl := Sum.inl_injective (u.injective h2)
          rw [succAbove_sidePos hne] at hk'
          rcases a.2 with h3 | h3
          exacts [r.2.1 (hk'.trans h3), r.2.2 (hk'.trans h3)]
        · simp at h1
    · exact Or.inl ⟨_, Or.inl ⟨r, ⟨r.1.succAbove k, by tauto⟩, k, _, rfl, succAbove_sidePos hne,
        rfl, rfl⟩⟩
  let I : V × Fin 4 → V × Fin 4 → Prop := fun y y' =>
    ∃ (a a' : {a : Fin 5 // a = p ∨ a = q}) (k l : Fin 4), a.1.succAbove k = a'.1 ∧
      a'.1.succAbove l = a.1 ∧ y = (.inl a, k) ∧ y' = (.inl a', l)
  have hY : ∀ y, (∃ s, M s y) ∨ ∃ y', I y y' := by
    rintro ⟨a | o, k⟩
    swap
    · exact Or.inl ⟨_, Or.inr ⟨o, k, rfl, rfl⟩⟩
    have hne : a.1.succAbove k ≠ a.1 := Fin.succAbove_ne _ _
    by_cases h : a.1.succAbove k = p ∨ a.1.succAbove k = q
    · exact Or.inr ⟨_, a, ⟨_, h⟩, k, _, rfl, succAbove_sidePos hne, rfl, rfl⟩
    · exact Or.inl ⟨_, Or.inl ⟨⟨a.1.succAbove k, by tauto⟩, a, _, k, succAbove_sidePos hne, rfl,
        rfl, rfl⟩⟩
  have hMI : ∀ {s y y'}, M s y → ¬I y y' := by
    rintro _ _ _ (⟨r, a, k, l, hk, hl, rfl, rfl⟩ | ⟨o, i, rfl, rfl⟩)
      ⟨b, b', k', l', hk', hl', h, h'⟩
    · obtain ⟨h1, rfl⟩ := Prod.mk.inj h
      obtain rfl := Sum.inl_injective h1
      rcases b'.2 with h3 | h3
      exacts [r.2.1 (hl.symm.trans (hk'.trans h3)), r.2.2 (hl.symm.trans (hk'.trans h3))]
    · cases (Prod.mk.inj h).1
  have hII : ∀ {y y' y''}, I y y' → I y y'' → y' = y'' := by
    rintro _ _ _ ⟨a, a', k, l, hk, hl, rfl, rfl⟩ ⟨b, b', k', l', hk', hl', h, rfl⟩
    obtain ⟨h1, rfl⟩ := Prod.mk.inj h
    obtain rfl := Sum.inl_injective h1
    obtain rfl : a' = b' := Subtype.ext (hk.symm.trans hk')
    rw [Fin.succAbove_right_injective (hl.trans hl'.symm)]
  have hN : ∀ y, ∃ y', (∃ s, M s y ∧ M (X.partner s) y') ∨ I y y' := by
    intro y
    rcases hY y with ⟨s, hs⟩ | ⟨y', hy'⟩
    · rcases hX (X.partner s) with ⟨y', hy'⟩ | ⟨-, h⟩
      · exact ⟨y', Or.inl ⟨s, hs, hy'⟩⟩
      · exact absurd hs (X.partner_involutive s ▸ h y)
    · exact ⟨y', Or.inr hy'⟩
  choose P hP using hN
  have hPM : ∀ {s y}, M s y → M (X.partner s) (P y) := by
    intro s y hs
    rcases hP y with ⟨s', h1, h2⟩ | h
    · rwa [(hM hs h1).2 rfl]
    · exact absurd h (hMI hs)
  have hPI : ∀ {y y'}, I y y' → P y = y' := by
    intro y y' h
    rcases hP y with ⟨s', h1, -⟩ | h'
    · exact absurd h (hMI h1)
    · exact hII h' h
  have hI : ∀ {y y'}, I y y' → I y' y := fun ⟨a, a', k, l, hk, hl, h, h'⟩ =>
    ⟨a', a, l, k, hl, hk, h', h⟩
  let sg : V → ℤˣ := Sum.elim (fun a => σ * (-1) ^ (a.1 : ℕ)) fun o => X.sign (u (.inr o))
  have hsM : ∀ {s y}, M s y → (-1) ^ (y.2 : ℕ) * sg y.1 = (-1) ^ (s.2 : ℕ) * X.sign s.1 := by
    rintro _ _ (⟨r, a, k, l, hk, hl, rfl, rfl⟩ | ⟨o, i, rfl, rfl⟩)
    · have key : ∀ A B e f σ : ℤˣ, A * e = -(B * f) → A * (σ * e) = B * (-σ * f) := by decide
      rw [hσ]
      exact key _ _ _ _ σ (sign_sidePos hk hl)
    · rfl
  have hsI : ∀ {y y'}, I y y' → (-1) ^ (y'.2 : ℕ) * sg y'.1 = -((-1) ^ (y.2 : ℕ) * sg y.1) := by
    rintro _ _ ⟨a, a', k, l, hk, hl, rfl, rfl⟩
    have key : ∀ A B e f σ : ℤˣ, A * e = -(B * f) → A * (σ * e) = -(B * (σ * f)) := by decide
    exact key _ _ _ _ σ (sign_sidePos hk hl)
  have : Finite Rest := Finite.of_injective (fun o => u (.inr o)) fun _ _ h => by simpa using h
  let Y : OrderedTriangulation :=
    { Tet := V
      fintypeTet := Fintype.ofFinite V
      sign := sg
      partner := P
      partner_involutive := fun y => by
        rcases hP y with ⟨s, h1, h2⟩ | h
        · have h3 := hPM h2
          rw [X.partner_involutive s] at h3
          exact (hM h3 h1).1 rfl
        · exact hPI (hI h)
      sign_partner := fun y hy => by
        rcases hP y with ⟨s, h1, h2⟩ | h
        · rw [hsM h1, hsM h2]
          exact X.sign_partner s fun h3 => hy ((hM h2 h1).1 h3)
        · exact hsI h }
  obtain ⟨v, hv, hv', hedge⟩ := exists_angles_of_balanced hpq.ne
    (fun r => α.angle (u (.inl r))) (fun r => α.angle_pos _) (fun r => α.sum_angle _) h2π
  let β : Y.Shape :=
    { angle := Sum.elim v fun o => α.angle (u (.inr o))
      angle_pos := by rintro (a | o); exacts [hv a, α.angle_pos _]
      sum_angle := by rintro (a | o); exacts [hv' a, α.sum_angle _] }
  -- the boundary
  have hB : ∀ s : X.BoundaryFace, ∃ y : Y.BoundaryFace, M s.1 y.1 := fun s => by
    obtain ⟨y, hy⟩ := (hX s.1).resolve_right fun h => h.1 s.2
    have h1 := hPM hy
    rw [s.2] at h1
    exact ⟨⟨y, (hM h1 hy).1 rfl⟩, hy⟩
  have hB' : ∀ y : Y.BoundaryFace, ∃ s : X.BoundaryFace, M s.1 y.1 := fun y => by
    obtain ⟨s, hs⟩ := (hY y.1).resolve_right fun ⟨y', h⟩ => by
      have h1 : y' = y.1 := (hPI h).symm.trans y.2
      obtain ⟨a, a', k, l, hk, hl, h2, h3⟩ := h1 ▸ h
      obtain rfl := Sum.inl_injective (Prod.mk.inj (h2.symm.trans h3)).1
      exact Fin.succAbove_ne _ _ hk
    have h1 := hPM hs
    rw [show P y.1 = y.1 from y.2] at h1
    exact ⟨⟨s, (hM h1 hs).2 rfl⟩, hs⟩
  choose f hf using hB
  choose g hg' using hB'
  let B : X.BoundaryFace ≃ Y.BoundaryFace :=
    ⟨f, g, fun s => Subtype.ext ((hM (hg' _) (hf s)).2 rfl),
      fun y => Subtype.ext ((hM (hf _) (hg' y)).1 rfl)⟩
  have hcorr : ∀ s y, M s y →
      (X.partner s = s → P y = y) ∧ (X.partner s ≠ s → P y ≠ y ∧ M (X.partner s) (P y)) :=
    fun s y h => have h1 := hPM h
      ⟨fun h2 => (hM (h2 ▸ h1) h).1 rfl, fun h2 => ⟨fun h3 => h2 ((hM h1 h).2 h3), h1⟩⟩
  have hglue : ∀ (a a' : {a : Fin 5 // a = p ∨ a = q}) (k l : Fin 4), a.1.succAbove k = a'.1 →
      a'.1.succAbove l = a.1 → P (.inl a, k) = (.inl a', l) :=
    fun a a' k l hk hl => hPI ⟨a, a', k, l, hk, hl, rfl, rfl⟩
  obtain ⟨a, a', a'', ha, ha', hmem⟩ := exists_three_of_two hpq
  let D : ThreeTwoData X Y B := ⟨Rest, p, q, a, a', a'', u, Equiv.refl _, hpq, ha, ha', hmem,
    fun o => rfl, hg, hglue, hcorr, hf⟩
  have hD : X.edge (u (.inl r₀)) s₀ = D.pivot :=
    D.edge_eq_pivot_iff.2 ((D.labelThree_inl r₀ s₀).trans (congrArg _ hs₀))
  exact ⟨Y, β, _, B, D, σ, hD.symm, hσ, fun a => rfl, fun o => rfl, h2π, hedge, rfl⟩

end QuantumTeichmuller

end
