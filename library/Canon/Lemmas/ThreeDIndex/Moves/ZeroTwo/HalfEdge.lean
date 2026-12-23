/-
The two halves of the common edge of a 0–2 move.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.HalfTube
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Edges
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Towers

/-!
# The halves of the common edge of a 0–2 move

A 0–2 move splits the common edge of the two faces in two, one half at each tetrahedron of the
pillow.  The walk around one half comes to the middle part of the pillow only at its start, and a
point of the pillow off its outer sides is glued to points of the pillow alone.

## Main results

* `SpineCalculus.Pillow.eq_of_near_half`: the walk around a half of the common edge.
* `SpineCalculus.Pillow.eq_of_gluedPoint_eq_pillowPoint`: the points of the pillow.
* `SpineCalculus.Pillow.sectors_half_ne_one`: a half of the common edge has several tetrahedra.
-/

noncomputable section

open Set Equiv TuraevViro TuraevViro.GluedTetrahedra
open ComparisonTheorems.IdealTriangulation
open scoped unitInterval

namespace SpineCalculus.Pillow

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'}

/-- The space glued from tetrahedra with all vertices cut off. -/
theorem exists_idealHomeomorph (hI : ∀ t a, T'.ideal t a) :
    ∃ e : GluedSpace T'.side T'.perm (fun _ _ => True) ≃ₜ GluedSpace T'.side T'.perm T'.ideal,
      ∀ t (x : IdealPiece), e (toGluedSpace T'.side T'.perm ⟨t, x⟩) = gluedPoint T' t x := by
  obtain ⟨e, he⟩ := exists_homeomorph_of_forall_ideal T' hI
  refine ⟨e.trans T'.homeo.symm, fun t x => ?_⟩
  rw [Homeomorph.trans_apply, Homeomorph.symm_apply_eq]
  exact he t x.1 x.2 _

/-- Glued directed edges lie on one edge. -/
theorem joinEdge_eq_of_eqvGen {x y : T'.Tet × Fin 4 × Fin 4}
    (h : Relation.EqvGen T'.DirectedEdgeStep x y) (hx : x.2.1 ≠ x.2.2) :
    T'.joinEdge x.1 x.2.1 x.2.2 = T'.joinEdge y.1 y.2.1 y.2.2 := by
  have key : ∀ x y : T'.Tet × Fin 4 × Fin 4, Relation.EqvGen T'.DirectedEdgeStep x y →
      (x.2.1 ≠ x.2.2 ↔ y.2.1 ≠ y.2.2) ∧ (x.2.1 ≠ x.2.2 →
        T'.joinEdge x.1 x.2.1 x.2.2 = T'.joinEdge y.1 y.2.1 y.2.2) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      obtain ⟨f, ht, hb, hc, rfl⟩ := hxy
      refine ⟨by simp, fun hx => ?_⟩
      rw [ht]
      exact (T'.joinEdge_glue f hx hb hc).symm
    | refl => exact ⟨Iff.rfl, fun _ => rfl⟩
    | symm x y _ ih => exact ⟨ih.1.symm, fun hx => (ih.2 (ih.1.2 hx)).symm⟩
    | trans x y z _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hx => (ih.2 hx).trans (ih'.2 (ih.1.1 hx))⟩
  exact (key x y h).2 hx

/-- The walk around an edge stays at this edge. -/
theorem joinEdge_turn (k : ℤ) (φ : T'.Tet × Perm (Fin 4)) :
    T'.joinEdge ((turn T'.perm_apex ^ k) φ).1 (((turn T'.perm_apex ^ k) φ).2 0)
      (((turn T'.perm_apex ^ k) φ).2 1) = T'.joinEdge φ.1 (φ.2 0) (φ.2 1) :=
  (joinEdge_eq_of_eqvGen (eqvGen_zpow T' k φ) (φ.2.injective.ne (by decide))).symm

/-- Where the second place is close to one half, only the first two or the last two coordinates
are both small. -/
theorem pair_of_small {x : IdealPiece} (hw : placeW x.1 ∈ Icc (31 / 64) (33 / 64))
    {τ : Perm (Fin 4)} (h : x.1 (τ 2) + x.1 (τ 3) ≤ 1 / 12) :
    (τ 2 = 2 ∨ τ 2 = 3) ∧ (τ 3 = 2 ∨ τ 3 = 3) ∨ (τ 0 = 2 ∨ τ 0 = 3) ∧ (τ 1 = 2 ∨ τ 1 = 3) := by
  have hs := sum_four' x
  have l : ∀ a, x.1 a ≤ 2 / 3 := fun a => x.2.2 a trivial
  have n : ∀ a, 0 ≤ x.1 a := x.2.1.1
  have hm := placeW_mul x
  have hh : height x.1 = x.1 2 + x.1 3 := rfl
  obtain ⟨h1, h2⟩ := hw
  have key : ∀ a b, (a = 0 ∨ a = 1) → (b = 2 ∨ b = 3) → ¬x.1 a + x.1 b ≤ 1 / 12 := by
    rintro a b (rfl | rfl) (rfl | rfl) h <;>
      nlinarith [l 0, l 1, l 2, l 3, n 0, n 1, n 2, n 3]
  have cases : ∀ τ : Perm (Fin 4), ((τ 2 = 2 ∨ τ 2 = 3) ∧ (τ 3 = 2 ∨ τ 3 = 3) ∨
      (τ 0 = 2 ∨ τ 0 = 3) ∧ (τ 1 = 2 ∨ τ 1 = 3)) ∨ ((τ 2 = 0 ∨ τ 2 = 1) ∧ (τ 3 = 2 ∨ τ 3 = 3)) ∨
        ((τ 3 = 0 ∨ τ 3 = 1) ∧ (τ 2 = 2 ∨ τ 2 = 3)) := by decide
  rcases cases τ with h' | ⟨h', h''⟩ | ⟨h', h''⟩
  · exact h'
  · exact absurd h (key _ _ h' h'')
  · exact absurd (by rwa [add_comm]) (key _ _ h' h'')

variable (m : ZeroTwoMove T T')

/-- The new edge differs from the halves of the common edge. -/
theorem middleEdge_ne_halfEdge (i : Fin 2) : m.middleEdge ≠ m.halfEdge i := by
  obtain ⟨E, h1, h2, -⟩ := m.exists_edgeEquiv
  rw [← h1, ← h2]
  exact E.injective.ne (by simp)

/-- The new edge in both tetrahedra of the pillow. -/
theorem joinEdge_middle (j : Fin 2) {v w : Fin 4} (hv : v = 2 ∨ v = 3) (hw : w = 2 ∨ w = 3)
    (h : v ≠ w) : T'.joinEdge (m.pillow j) (m.label j v) (m.label j w) = m.middleEdge := by
  have key : T'.joinEdge (m.pillow j) (m.label j 2) (m.label j 3) = m.middleEdge := by
    fin_cases j
    · rfl
    · exact m.joinEdge_pillow_succ 0 (by decide) (by decide)
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
  · exact absurd rfl h
  · exact key
  · rw [joinEdge_comm, key]
  · exact absurd rfl h

/-- A half of the common edge in its tetrahedron of the pillow. -/
theorem joinEdge_half (j : Fin 2) {v w : Fin 4} (hv : v = 0 ∨ v = 1) (hw : w = 0 ∨ w = 1)
    (h : v ≠ w) : T'.joinEdge (m.pillow j) (m.label j v) (m.label j w) = m.halfEdge j := by
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
  · exact absurd rfl h
  · rfl
  · exact T'.joinEdge_comm _ _ _
  · exact absurd rfl h

/-- The walk around a half of the common edge comes to the middle part of the pillow only at its
start. -/
theorem eq_of_near_half
    (hrev : ∀ t b c, b ≠ c → ¬Relation.EqvGen T'.DirectedEdgeStep (t, b, c) (t, c, b))
    {i j : Fin 2} {k : ℤ} {x w : IdealPiece} (hx : placeW x.1 ∈ Icc (31 / 64) (33 / 64))
    (hw : w.1 2 + w.1 3 ≤ 1 / 12)
    (h : flagPoint ((turn T'.perm_apex ^ k) (m.pillow i, m.label i)) w =
      ⟨m.pillow j, permPoint (m.label j) x⟩) :
    j = i ∧ (turn T'.perm_apex ^ k) (m.pillow i, m.label i) = (m.pillow i, m.label i) ∧ w = x := by
  have he := joinEdge_turn (T' := T') k (m.pillow i, m.label i)
  have hr1 := zpow_turn_ne T'.perm_apex k (m.pillow i, m.label i)
  have hr2 := zpow_turn_ne' T'.perm_apex k (m.pillow i, m.label i)
  have hr3 : (turn T'.perm_apex ^ k) (m.pillow i, m.label i) ≠
      reorder T'.Tet (swap 0 1) (m.pillow i, m.label i) := fun e =>
    hrev _ _ _ ((m.label i).injective.ne (by decide)) ((eqvGen_swap_iff T' _).2 ⟨k, e⟩)
  set ψ := (turn T'.perm_apex ^ k) (m.pillow i, m.label i) with hψ
  obtain ⟨u, π⟩ := ψ
  have h1 : u = m.pillow j := congrArg Sigma.fst h
  have h2 : w.1 ∘ π.symm = x.1 ∘ (m.label j).symm := congrArg (fun p => p.2.1) h
  obtain rfl := h1
  obtain ⟨τ, rfl⟩ : ∃ τ, π = m.label j * τ := ⟨(m.label j)⁻¹ * π, by simp⟩
  have h3 : ∀ a, w.1 a = x.1 (τ a) := fun a => by
    have : w.1 ((m.label j * τ).symm ((m.label j * τ) a)) =
      x.1 ((m.label j).symm ((m.label j * τ) a)) := congrFun h2 _
    rwa [symm_apply_apply, Perm.mul_apply, symm_apply_apply] at this
  rw [h3, h3] at hw
  have h01 : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
  simp only [Perm.mul_apply] at he
  rcases pair_of_small hx hw with ⟨h4, h5⟩ | ⟨h4, h5⟩
  swap
  · exact absurd ((joinEdge_middle m j h4 h5 h01).symm.trans he) (middleEdge_ne_halfEdge m i)
  have cases : ∀ τ : Perm (Fin 4), (τ 2 = 2 ∨ τ 2 = 3) → (τ 3 = 2 ∨ τ 3 = 3) →
      ((τ 0 = 0 ∨ τ 0 = 1) ∧ (τ 1 = 0 ∨ τ 1 = 1)) ∧
        (τ = 1 ∨ τ = swap 0 1 ∨ τ = swap 2 3 ∨ τ = swap 0 1 * swap 2 3) := by decide
  obtain ⟨⟨h6, h7⟩, h8⟩ := cases τ h4 h5
  have hij : m.halfEdge j = m.halfEdge i := (joinEdge_half m j h6 h7 h01).symm.trans he
  obtain rfl : j = i := by
    by_contra hne
    fin_cases i <;> fin_cases j <;> first | exact hne rfl | exact m.halfEdge_ne hij |
      exact m.halfEdge_ne hij.symm
  rcases h8 with rfl | rfl | rfl | rfl
  · exact ⟨rfl, by rw [mul_one], Subtype.ext (funext h3)⟩
  · exact absurd rfl hr3
  · exact absurd rfl hr1
  · exact absurd rfl hr2

/-- A point of the pillow off its outer sides is glued to no point of another tetrahedron. -/
theorem eq_of_gluedPoint_eq_pillowPoint (hI : ∀ t a, T'.ideal t a) {j : Fin 2} {x y : IdealPiece}
    (h2 : x.1 2 ≠ 0) (h3 : x.1 3 ≠ 0) {u : T'.Tet} (h : pillowPoint m j x = gluedPoint T' u y) :
    ∃ i, u = m.pillow i ∧ y = permPoint (m.label i) x ∧ (i = j ∨ x.1 0 = 0 ∨ x.1 1 = 0) := by
  refine of_gluedPoint_eq hI (P := fun u y => ∃ i, u = m.pillow i ∧
    y = permPoint (m.label i) x ∧ (i = j ∨ x.1 0 = 0 ∨ x.1 1 = 0)) ?_ h ⟨j, rfl, rfl, .inl rfl⟩
  rintro _ _ a ha ⟨i, rfl, rfl, -⟩
  obtain ⟨o, rfl⟩ := (m.label i).surjective a
  rw [permPoint_apply_apply] at ha
  have ho : o = 0 ∨ o = 1 := by
    have : o ≠ 2 := fun e => h2 (e ▸ ha)
    have : o ≠ 3 := fun e => h3 (e ▸ ha)
    omega
  obtain ⟨e1, e2⟩ := m.glue_pillow_inner i o ho
  refine ⟨i + 1, by rw [e1], ?_, ?_⟩
  · rw [e2, permPoint_permPoint, inv_mul_cancel_right]
  · rcases ho with rfl | rfl
    exacts [.inr (.inl ha), .inr (.inr ha)]

/-- There is more than one tetrahedron around a half of the common edge. -/
theorem sectors_half_ne_one (i : Fin 2) :
    sectors T'.perm_apex (m.pillow i, m.label i) ≠ 1 := by
  intro h
  have h1 : (turn T'.perm_apex ^ (1 : ℤ)) (m.pillow i, m.label i) = (m.pillow i, m.label i) :=
    (zpow_turn_eq_iff _ _ _).2 (by rw [h]; simp)
  have h2 : (T'.neighbourSide (m.pillow i) (m.label i (cavityApex 1))).1 = m.pillow i :=
    congrArg Prod.fst h1
  rw [(m.glue_pillow_outer i 1).1] at h2
  exact (m.keep _).2 ⟨i, h2.symm⟩

end SpineCalculus.Pillow

end
