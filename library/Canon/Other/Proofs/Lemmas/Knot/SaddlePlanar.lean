import Canon.Other.Proofs.Knot.Diagram.MorseMove
import Canon.Other.Proofs.Lemmas.Knot.SmoothingPlanar
import Canon.Other.Proofs.Lemmas.Knot.Slots
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# A saddle move of a planar diagram gives a planar diagram

Planarity is the existence of a potential on the faces for every circulation on the edges. A
circulation of the rewired code becomes one of the old code after the difference of the flows of
the two new edges is sent along the boundary of the face that holds the band.
-/

namespace Canon.UnorientedDiagram

variable {D : UnorientedDiagram} {x u : Fin D.numCrossings × Fin 4}
  {e' : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4}
  {z' : Fin D.numCrossings × Fin 4 → ℝ}

/-- The turns that follow edges join `x` to `u` when these lie on one face. -/
theorem exists_iterate_of_face (h : D.faceSetoid x u) :
    ∃ m : ℕ, (fun y => D.turn (D.edge y))^[m] x = u := by
  classical
  let σ : Equiv.Perm (Fin D.numCrossings × Fin 4) := Equiv.ofBijective _
    (Finite.injective_iff_bijective.1 (D.turn_injective.comp D.edge.injective))
  have hle : D.faceSetoid ≤ Equiv.Perm.SameCycle.setoid σ := by
    refine Setoid.eqvGen_le ?_
    rintro y _ (rfl | rfl)
    · exact ⟨1, by simp [σ]⟩
    · exact Equiv.Perm.SameCycle.refl σ y
  obtain ⟨i, -, -, hi⟩ := (hle h).exists_pow_eq σ
  exact ⟨i, by rw [← hi, Equiv.Perm.coe_pow]; rfl⟩

/-- If two edges of a planar code are rejoined crosswise inside a face, or join two pieces, every
circulation of the new code has a potential on its faces. -/
theorem IsPlanar.exists_potential_rewire (hD : D.IsPlanar) (hxu : x ≠ u) (hxu' : D.edge x ≠ u)
    (hex : e' x = D.edge u) (heu : e' u = D.edge x) (he' : Function.Involutive e')
    (heq : ∀ y, y ≠ x → y ≠ u → y ≠ D.edge x → y ≠ D.edge u → e' y = D.edge y)
    (hband : D.faceSetoid x u ∨ ¬ D.pieceSetoid x u)
    (hz : ∀ y, z' (e' y) = -z' y) (hz' : ∀ c, ∑ s, z' (c, s) = 0) :
    ∃ ψ : Fin D.numCrossings × Fin 4 → ℝ,
      (∀ y, ψ (D.turn (e' y)) = ψ y) ∧ ∀ y, ψ (e' y) - ψ y = z' y := by
  classical
  have hx_ne : D.edge x ≠ x := D.edge_ne x
  have hu_ne : D.edge u ≠ u := D.edge_ne u
  have hxu'' : D.edge u ≠ x := fun h => hxu' (by rw [← h, D.edge_edge])
  have zex : z' (D.edge x) = -z' u := by rw [← heu, hz]
  have zeu : z' (D.edge u) = -z' x := by rw [← hex, hz]
  set jump := fun y => (if y = x then z' x - z' u else 0) - (if y = u then z' x - z' u else 0)
    with hjump
  -- a chain on the corners that sends the difference of the flows round the face
  obtain ⟨f, hf, hshift⟩ : ∃ f : Fin D.numCrossings × Fin 4 → ℝ,
      (∀ y, f (D.turn (D.edge y)) = f y + jump y) ∧
      ((D.faceSetoid x u ∧ f u - f x = z' x - z' u) ∨
        (¬ D.pieceSetoid x u ∧ f u = f x ∧ z' x = z' u)) := by
    by_cases hface : D.faceSetoid x u
    · set φ := fun y => D.turn (D.edge y)
      have hφ : Function.Injective φ := D.turn_injective.comp D.edge.injective
      have hex' := exists_iterate_of_face hface
      set m := Nat.find hex' with hm
      have hmu : φ^[m] x = u := Nat.find_spec hex'
      refine ⟨fun y => ∑ k ∈ Finset.range m, if φ^[k + 1] x = y then z' x - z' u else 0,
        fun y => ?_, .inl ⟨hface, ?_⟩⟩
      · have h₁ : (∑ k ∈ Finset.range m, if φ^[k + 1] x = φ y then z' x - z' u else 0) =
            ∑ k ∈ Finset.range m, if φ^[k] x = y then z' x - z' u else 0 :=
          Finset.sum_congr rfl fun k _ => by
            rw [Function.iterate_succ_apply']
            exact if_congr hφ.eq_iff rfl rfl
        have h₂ := Finset.sum_range_succ' (fun k => if φ^[k] x = y then z' x - z' u else 0) m
        rw [Finset.sum_range_succ, hmu] at h₂
        simp only [Function.iterate_zero, id_eq] at h₂
        show (∑ k ∈ Finset.range m, if φ^[k + 1] x = φ y then z' x - z' u else 0) =
          (∑ k ∈ Finset.range m, if φ^[k + 1] x = y then z' x - z' u else 0) + jump y
        rw [h₁]
        rcases eq_or_ne y x with rfl | e₁
        · simp [hjump, hxu, Ne.symm hxu] at h₂ ⊢
          linarith
        rcases eq_or_ne y u with rfl | e₂
        · simp [hjump, hxu, Ne.symm hxu] at h₂ ⊢
          linarith
        simp [hjump, e₁, e₂, Ne.symm e₁, Ne.symm e₂] at h₂ ⊢
        linarith
      · obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := by
          refine ⟨m - 1, (Nat.succ_pred_eq_of_ne_zero fun h0 => hxu ?_).symm⟩
          rwa [h0] at hmu
        show (∑ j ∈ Finset.range m, if φ^[j + 1] x = u then z' x - z' u else 0) -
          (∑ j ∈ Finset.range m, if φ^[j + 1] x = x then z' x - z' u else 0) = _
        rw [Finset.sum_eq_single k (fun j hj hjk => if_neg fun h => ?_) (by simp [hk]),
          Finset.sum_eq_zero fun j hj => if_neg fun h => ?_, if_pos (by rw [← hk]; exact hmu),
          sub_zero]
        · rw [Finset.mem_range] at hj
          exact Nat.find_min hex' (m := m - (j + 1)) (by omega) (by
            conv_rhs => rw [← hmu, show m = m - (j + 1) + (j + 1) from by omega,
              Function.iterate_add_apply, h])
        · rw [Finset.mem_range] at hj
          exact Nat.find_min hex' (m := j + 1) (by omega) h
    · have hpiece := hband.resolve_left hface
      have hK : ∀ c s, D.pieceSetoid x (c, s) ↔ D.pieceSetoid x (c, 0) := by
        have h₁ : ∀ y, D.pieceSetoid x (D.turn y) ↔ D.pieceSetoid x y := fun y =>
          ⟨fun h => D.pieceSetoid.trans h (D.pieceSetoid.symm (.rel _ _ (Or.inr rfl))),
            fun h => D.pieceSetoid.trans h (.rel _ _ (Or.inr rfl))⟩
        intro c s
        have a := h₁ (c, 0); have b := h₁ (c, 1); have d := h₁ (c, 2)
        simp only [turn, show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
          show (2 : Fin 4) + 1 = 3 from rfl] at a b d
        fin_cases s <;> simp_all
      have hKe : ∀ y, D.pieceSetoid x (D.edge y) ↔ D.pieceSetoid x y := fun y =>
        ⟨fun h => D.pieceSetoid.trans h (D.pieceSetoid.symm (.rel _ _ (Or.inl rfl))),
          fun h => D.pieceSetoid.trans h (.rel _ _ (Or.inl rfl))⟩
      set w := fun y => if D.pieceSetoid x y then z' y else 0 with hw
      have hsum : ∑ y, w y = 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun c _ => ?_
        simp only [hw, hK c]
        by_cases h : D.pieceSetoid x (c, 0) <;> simp [h, hz']
      have hpair : ∀ y, w y + w (D.edge y) =
          (if y = x then z' x - z' u else 0) + (if y = D.edge x then z' x - z' u else 0) := by
        intro y
        simp only [hw, hKe]
        by_cases hy : D.pieceSetoid x y
        · have hyu : y ≠ u := fun h => hpiece (h ▸ hy)
          have hyeu : y ≠ D.edge u := fun h => hpiece ((hKe u).1 (h ▸ hy))
          rw [if_pos hy, if_pos hy]
          by_cases h₁ : y = x
          · subst h₁; rw [if_pos rfl, if_neg (Ne.symm hx_ne), zex]; ring
          by_cases h₂ : y = D.edge x
          · subst h₂; rw [if_neg h₁, if_pos rfl, D.edge_edge, zex]; ring
          rw [if_neg h₁, if_neg h₂, ← heq y h₁ hyu h₂ hyeu, hz]; ring
        · have h₁ : y ≠ x := by rintro rfl; exact hy (D.pieceSetoid.refl' _)
          have h₂ : y ≠ D.edge x := by rintro rfl; exact hy ((hKe x).2 (D.pieceSetoid.refl' _))
          rw [if_neg hy, if_neg hy, if_neg h₁, if_neg h₂]
      have hab : z' x = z' u := by
        have := Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) => hpair y
        rw [Finset.sum_add_distrib, Equiv.sum_comp D.edge w, hsum, Finset.sum_add_distrib] at this
        simp at this
        linarith
      exact ⟨fun _ => 0, fun y => by simp [hjump, hab], .inr ⟨hpiece, rfl, hab⟩⟩
  have hfturn : ∀ y, f (D.turn y) = f (D.edge y) + jump (D.edge y) := fun y => by
    have := hf (D.edge y)
    rwa [D.edge_edge] at this
  set z := fun y => z' y - (f (D.turn y) - f y) with hzdef
  have hsum : ∀ c, ∑ s, z (c, s) = 0 := by
    intro c
    have h := hz' c
    simp only [Fin.sum_univ_four, hzdef, turn, show (0 : Fin 4) + 1 = 1 from rfl,
      show (1 : Fin 4) + 1 = 2 from rfl, show (2 : Fin 4) + 1 = 3 from rfl,
      show (3 : Fin 4) + 1 = 0 from rfl] at h ⊢
    linarith
  have hanti : ∀ y, z (D.edge y) = -z y := by
    intro y
    simp only [hzdef, hfturn, D.edge_edge, hjump]
    by_cases h₁ : y = x
    · subst h₁; simp [hxu, hx_ne, hxu', zex]; ring
    by_cases h₂ : y = u
    · subst h₂; simp [Ne.symm hxu, hu_ne, hxu'', zeu]; ring
    by_cases h₃ : y = D.edge x
    · subst h₃; simp [D.edge_edge, h₁, h₂, hxu, zex]; ring
    by_cases h₄ : y = D.edge u
    · subst h₄; simp [D.edge_edge, h₁, h₂, Ne.symm hxu, zeu]; ring
    have e₁ : D.edge y ≠ x := fun h => h₃ (by rw [← h, D.edge_edge])
    have e₂ : D.edge y ≠ u := fun h => h₄ (by rw [← h, D.edge_edge])
    have := hz y
    rw [heq y h₁ h₂ h₃ h₄] at this
    simp [h₁, h₂, e₁, e₂, this]
    ring
  obtain ⟨ψ₀, hface₀, hjump₀⟩ := hD.exists_potential hanti hsum
  obtain ⟨ψ, hface, hjump', hends⟩ : ∃ ψ : Fin D.numCrossings × Fin 4 → ℝ,
      (∀ y, ψ (D.turn (D.edge y)) = ψ y) ∧ (∀ y, ψ (D.edge y) - ψ y = z y) ∧
      ψ u + f u - (ψ x + f x) = z' x - z' u := by
    rcases hshift with ⟨hsame, hfu⟩ | ⟨hpiece, hfu, hab⟩
    · refine ⟨ψ₀, hface₀, hjump₀, ?_⟩
      have hle : D.faceSetoid ≤ Setoid.ker ψ₀ := by
        refine Setoid.eqvGen_le ?_
        rintro y _ (rfl | rfl)
        · exact (hface₀ y).symm
        · rfl
      have : ψ₀ x = ψ₀ u := hle hsame
      linarith
    · have hstep : ∀ y w, D.pieceSetoid y w →
          (D.pieceSetoid x y ↔ D.pieceSetoid x w) := fun y w h =>
        ⟨fun h' => D.pieceSetoid.trans h' h, fun h' => D.pieceSetoid.trans h' (D.pieceSetoid.symm h)⟩
      refine ⟨fun y => ψ₀ y + if D.pieceSetoid x y then ψ₀ u - ψ₀ x else 0, fun y => ?_,
        fun y => ?_, ?_⟩
      · simp only [hface₀, ← hstep y (D.turn (D.edge y))
          (D.pieceSetoid.trans (.rel _ _ (Or.inl rfl)) (.rel _ _ (Or.inr rfl)))]
      · simp only [← hstep y (D.edge y) (.rel _ _ (Or.inl rfl)), ← hjump₀ y]
        ring
      · simp [hpiece, hfu, hab]
  have hall : ∀ y, ψ (e' y) + f (e' y) - (ψ y + f y) = z' y := by
    suffices key : ∀ y, y = x ∨ y = u ∨ (y ≠ x ∧ y ≠ u ∧ y ≠ D.edge x ∧ y ≠ D.edge u) →
        ψ (e' y) + f (e' y) - (ψ y + f y) = z' y by
      intro y
      by_cases h₁ : y = x; · exact key y (.inl h₁)
      by_cases h₂ : y = u; · exact key y (.inr (.inl h₂))
      by_cases h₃ : y = D.edge x
      · have := key u (.inr (.inl rfl))
        rw [heu] at this
        rw [h₃, ← heu, he', heu, zex]
        linarith
      by_cases h₄ : y = D.edge u
      · have := key x (.inl rfl)
        rw [hex] at this
        rw [h₄, ← hex, he', hex, zeu]
        linarith
      exact key y (.inr (.inr ⟨h₁, h₂, h₃, h₄⟩))
    rintro y (rfl | rfl | ⟨h₁, h₂, h₃, h₄⟩)
    · have h := hjump' u
      simp only [hzdef, hfturn, hjump, if_neg hxu'', if_neg hu_ne] at h
      rw [hex]
      linarith
    · have h := hjump' x
      simp only [hzdef, hfturn, hjump, if_neg hxu', if_neg hx_ne] at h
      rw [heu]
      linarith
    · have h := hjump' y
      have e₁ : D.edge y ≠ x := fun h => h₃ (by rw [← h, D.edge_edge])
      have e₂ : D.edge y ≠ u := fun h => h₄ (by rw [← h, D.edge_edge])
      simp only [hzdef, hfturn, hjump, if_neg e₁, if_neg e₂] at h
      rw [heq y h₁ h₂ h₃ h₄]
      linarith
  refine ⟨fun y => ψ y + f y, fun y => ?_, hall⟩
  have h₁ := hjump' (e' y)
  have h₂ := hface (D.edge (e' y))
  rw [D.edge_edge] at h₂
  have h₃ := hall y
  have h₄ := hz y
  simp only [hzdef] at h₁
  linarith

end Canon.UnorientedDiagram

namespace Canon.LinkDiagram

variable {D : LinkDiagram}

theorem isPlanar_saddle_betweenEdges {x u : Fin D.numCrossings × Fin 4}
    (hx : D.isOutgoing x = true) (hu : D.isOutgoing u = true) (ne : x ≠ u) (h : D.CanBand x u)
    (hD : D.IsPlanar) : (D.saddle (.betweenEdges x u hx hu ne h)).IsPlanar := by
  classical
  set b : D.SaddleBand := .betweenEdges x u hx hu ne h
  have hne : ∀ v w, D.isOutgoing v = true → D.isOutgoing w = true → D.edge v ≠ w :=
    fun v w hv hw h' => by
      have := D.isOutgoing_edge v
      rw [h', hv, hw] at this
      simp at this
  refine UnorientedDiagram.isPlanar_of_exists_potential fun z hz hz' => ?_
  set e' : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 :=
    ⇑(b.rewire * D.edge) with he'
  have hinv : Function.Involutive e' := (D.saddle b).edge_edge
  have hex : e' x = D.edge u := by
    show Equiv.swap x u (Equiv.swap (D.edge x) (D.edge u) (D.edge x)) = D.edge u
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (hne u x hu hx) (hne u u hu hu)]
  have heu : e' u = D.edge x := by
    show Equiv.swap x u (Equiv.swap (D.edge x) (D.edge u) (D.edge u)) = D.edge x
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (hne x x hx hx) (hne x u hx hu)]
  have heq : ∀ y, y ≠ x → y ≠ u → y ≠ D.edge x → y ≠ D.edge u → e' y = D.edge y := by
    intro y h₁ h₂ h₃ h₄
    show Equiv.swap x u (Equiv.swap (D.edge x) (D.edge u) (D.edge y)) = D.edge y
    rw [Equiv.swap_apply_of_ne_of_ne (D.edge.injective.ne h₁) (D.edge.injective.ne h₂),
      Equiv.swap_apply_of_ne_of_ne (fun h => h₃ (by rw [← h, D.edge_edge]))
        fun h => h₄ (by rw [← h, D.edge_edge])]
  by_cases hp : D.pieceSetoid x u
  · rcases h ((mem_closureUnder_iff D.edge.injective D.turn_injective).2 hp) with hf | hf
    · exact hD.exists_potential_rewire ne (hne x u hx hu) hex heu hinv heq (.inl <|
        (mem_closureUnder_iff (D.turn_injective.comp D.edge.injective) Function.injective_id).1 hf)
        hz hz'
    · refine hD.exists_potential_rewire (D.edge.injective.ne ne) ?_ ?_ ?_ hinv
        (fun y h₁ h₂ h₃ h₄ => ?_) (.inl <|
        (mem_closureUnder_iff (D.turn_injective.comp D.edge.injective) Function.injective_id).1 hf)
        hz hz'
      · rw [D.edge_edge]; exact fun h => hne u x hu hx h.symm
      · rw [D.edge_edge, ← heu]
        exact hinv u
      · rw [D.edge_edge, ← hex]
        exact hinv x
      · rw [D.edge_edge] at h₃ h₄
        exact heq y h₃ h₄ h₁ h₂
  · exact hD.exists_potential_rewire ne (hne x u hx hu) hex heu hinv heq (.inr hp) hz hz'

/-- A saddle move of a planar diagram gives a planar diagram. -/
theorem isPlanar_saddle (hD : D.IsPlanar) (b : D.SaddleBand) : (D.saddle b).IsPlanar := by
  cases b with
  | betweenEdges x u hx hu ne h => exact isPlanar_saddle_betweenEdges hx hu ne h hD
  | _ => exact hD

end Canon.LinkDiagram
