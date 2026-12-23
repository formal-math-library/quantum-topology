/-
The pairing of the sides of the tetrahedra of a closed braid.
-/
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Edges

/-!
# The gluing of the complex of a closed braid

Every face of `QuantumHyperbolic.BraidComplex` is on two sides of tetrahedra: a face at a crossing
on two corners, a face of the poles at an end on a corner and on the tetrahedron of the edge there,
a face of a pole and an edge on the two tetrahedra of the edge.  Gluing along them keeps the
numbers of the vertices and so their order.

## Main definitions

* `QuantumHyperbolic.BraidComplex.edgeAt`: the edge at an end.
* `QuantumHyperbolic.BraidComplex.side`, `perm`: the sides of the faces and the gluing maps.

## Main results

* `QuantumHyperbolic.BraidComplex.code_perm`: glued vertices have one number.
* `QuantumHyperbolic.BraidComplex.strictMono_code`: the numbers increase with the places.
-/

noncomputable section

open scoped Classical

namespace QuantumHyperbolic.BraidComplex

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The edge at an end: the one that starts at a leaving end or stops at an arriving one. -/
def edgeAt (h : End w) : Edge w :=
  if hl : h.2.1 = false then (existsUnique_target_eq w h hl).choose else (h.1, h.2.2)

/-- A leaving end is the first end of its edge, an arriving one the last. -/
theorem end_edgeAt (h : End w) :
    (bif h.2.1 then source w (edgeAt w h) else target w (edgeAt w h)) = h := by
  obtain ⟨c, _ | _, i⟩ := h
  · simp only [edgeAt, dite_true, cond_false]
    exact (existsUnique_target_eq w (c, false, i) rfl).choose_spec.1
  · rfl

/-- The edge at the first end of an edge is that edge. -/
theorem edgeAt_source (e : Edge w) : edgeAt w (source w e) = e := rfl

/-- The edge at the last end of an edge is that edge. -/
theorem edgeAt_target (e : Edge w) : edgeAt w (target w e) = e :=
  target_injective w (by simpa using end_edgeAt w (target w e))

/-- The ends of a corner are over and under. -/
theorem isOver_cornerEnd (k : Fin w.length × Bool × Bool) (o : Bool) :
    isOver w (cornerEnd w k o) = o := by
  obtain ⟨c, b, v⟩ := k
  cases b <;> cases v <;> cases o <;> cases hs : sgn w c <;> simp [cornerEnd, isOver, hs]

/-- A corner with the slot or leaving bit of an end has that end. -/
theorem cornerEnd_self (h : End w) (b : Bool) :
    cornerEnd w (h.1, b, bif b then h.2.2 else h.2.1) (isOver w h) = h := by
  obtain ⟨c, l, i⟩ := h
  cases b <;> cases l <;> cases i <;> cases hs : sgn w c <;> simp [cornerEnd, isOver, hs]

/-- The numbers of two ends are equal only at one crossing with equal strands. -/
theorem endCode_inj {h h' : End w} :
    endCode w h = endCode w h' ↔ h.1 = h'.1 ∧ isOver w h = isOver w h' := by
  refine ⟨fun e => ?_, fun ⟨h₁, h₂⟩ => by simp [endCode, h₁, h₂]⟩
  simp only [endCode] at e
  cases ho : isOver w h <;> cases ho' : isOver w h' <;> simp [ho, ho'] at e ⊢ <;>
    first | exact Fin.ext (by omega) | omega

/-- The two ends of an edge have different numbers. -/
theorem endCode_target_ne (e : Edge w) : endCode w (target w e) ≠ endCode w (source w e) := by
  intro h
  obtain ⟨hc, ho⟩ := (endCode_inj w).1 h
  have hc' : (target w e).1 = e.1 := hc
  have hs := slot_target w e
  obtain ⟨c, i⟩ := e
  rcases ht : target w (c, i) with ⟨c', l, i'⟩
  have hl : l = false := by simpa [ht] using target_snd_fst w (c, i)
  rw [ht] at hc' hs ho
  obtain rfl : c' = c := hc'
  subst hl
  cases i <;> cases i' <;> cases hg : sgn w c' <;> simp [isOver, source, slot, hg] at hs ho ⊢

/-- The numbers of the vertices increase with their places. -/
theorem strictMono_code (t : Tet w) : StrictMono (code w t) := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  rcases t with k | ⟨e, s⟩
  · fin_cases i <;> simp [code]; omega
  · have hne := endCode_target_ne w e
    have h2 : ∀ h, 2 ≤ endCode w h := fun h => by simp only [endCode]; omega
    have := h2 (source w e); have := h2 (target w e)
    cases hr : reversed w e <;> fin_cases i <;> simp [code, hr] <;>
      simp [reversed] at hr <;> omega

/-- The numbers are below `2 + 2 L`. -/
theorem code_lt (t : Tet w) (a : Fin 4) : code w t a < 2 + 2 * w.length := by
  refine lt_of_le_of_lt ((strictMono_code w t).monotone (Fin.le_last a)) ?_
  rcases t with ⟨c, b⟩ | ⟨e, s⟩
  · have := c.isLt
    simp [code]; omega
  · have := (source w e).1.isLt
    have := (target w e).1.isLt
    have := Bool.toNat_le (isOver w (source w e))
    have := Bool.toNat_le (isOver w (target w e))
    cases hr : reversed w e <;> simp [code, hr, endCode] <;> omega

/-- The first two vertices are the poles. -/
theorem code_zero_one (t : Tet w) : code w t 0 = 0 ∧ code w t 1 = 1 := by
  rcases t with k | ⟨e, s⟩
  · exact ⟨rfl, rfl⟩
  · cases hr : reversed w e <;> simp [code, hr]

/-- The side of a face: `false` for the first. -/
def sideBit : Tet w → Fin 4 → Bool
  | .inl k => ![k.2.1, k.2.1, false, false]
  | .inr (_, s) => ![s, s, true, true]

/-- The sides of a face. -/
def toSide : Face w × Bool → Tet w × Fin 4
  | (.atCrossing h, s) => (.inl (h.1, s, bif s then h.2.2 else h.2.1), bif isOver w h then 0 else 1)
  | (.atPoles h i, false) =>
      (.inl (h.1, i == h.2.2, bif i == h.2.2 then h.2.2 else h.2.1),
        bif isOver w h then 2 else 3)
  | (.atPoles h i, true) =>
      (.inr (edgeAt w h, i), bif h.2.1 == reversed w (edgeAt w h) then 2 else 3)
  | (.atEdge e u, s) => (.inr (e, s), bif u then 1 else 0)

/-- The sides of the faces are all sides, once each. -/
def side : Face w × Bool ≃ Tet w × Fin 4 where
  toFun := toSide w
  invFun x := (face w x.1 x.2, sideBit w x.1 x.2)
  left_inv := by
    rintro ⟨f, s⟩
    rcases f with h | ⟨h, i⟩ | ⟨e, u⟩
    · have hc := cornerEnd_self w h s
      cases ho : isOver w h <;> rw [ho] at hc <;> cases s <;>
        simp_all [toSide, face, sideBit]
    · cases s
      · have hc := cornerEnd_self w h (i == h.2.2)
        obtain ⟨c, l, j⟩ := h
        cases ho : isOver w (c, l, j) <;> rw [ho] at hc <;> cases i <;> cases j <;>
          simp_all [toSide, face, sideBit, cornerSide]
      · have hh := end_edgeAt w h
        cases hl : h.2.1 <;> cases hr : reversed w (edgeAt w h) <;>
          simp_all [toSide, face, sideBit]
    · cases u <;> cases s <;> cases hr : reversed w e <;> simp [toSide, face, sideBit, hr]
  right_inv := by
    rintro ⟨t, a⟩
    rcases t with ⟨c, b, v⟩ | ⟨e, s⟩
    · fin_cases a <;> cases b <;> cases v <;> cases hs : sgn w c <;>
        simp [toSide, face, sideBit, cornerEnd, cornerSide, isOver, hs]
    · fin_cases a <;> cases hr : reversed w e <;>
        simp [toSide, face, sideBit, hr, edgeAt_source, edgeAt_target, target_snd_fst] <;>
        simp [source]

/-- The face opposite to a place is the face of that side. -/
theorem side_symm_fst (t : Tet w) (a : Fin 4) : ((side w).symm (t, a)).1 = face w t a := rfl

/-- The gluing maps: two places change at most. -/
def perm (f : Face w) : Equiv.Perm (Fin 4) :=
  Equiv.swap (side w (f, false)).2 (side w (f, true)).2

/-- The gluing map carries the missing vertex to the missing vertex. -/
theorem perm_apex (f : Face w) : perm w f (side w (f, false)).2 = (side w (f, true)).2 :=
  Equiv.swap_apply_left _ _

/-- The end of a face of the poles has its number in both of its tetrahedra. -/
theorem code_edgeAt (h : End w) (i : Bool) :
    code w (.inr (edgeAt w h, i)) (bif h.2.1 == reversed w (edgeAt w h) then 3 else 2) =
      endCode w h := by
  have hh := end_edgeAt w h
  cases hl : h.2.1 <;> cases hr : reversed w (edgeAt w h) <;> simp_all [code]

/-- Glued vertices have one number. -/
theorem code_perm (f : Face w) {b : Fin 4} (hb : b ≠ (side w (f, false)).2) :
    code w (side w (f, true)).1 (perm w f b) = code w (side w (f, false)).1 b := by
  revert hb
  rcases f with h | ⟨h, i⟩ | ⟨e, u⟩
  · intro hb
    simp only [perm, side, Equiv.coe_fn_mk, toSide, Equiv.swap_self, Equiv.refl_apply]
    rfl
  · simp only [perm, side, Equiv.coe_fn_mk, toSide]
    have he := code_edgeAt w h i
    obtain ⟨h0, h1⟩ := code_zero_one w (.inr (edgeAt w h, i))
    cases ho : isOver w h <;> cases hl : (h.2.1 == reversed w (edgeAt w h)) <;>
      simp [hl, endCode, ho] at he <;> fin_cases b <;>
      simp [Equiv.swap_apply_def, code] at h0 h1 he ⊢ <;>
      first | exact h0 | exact h1 | omega
  · intro hb
    cases u <;> cases hr : reversed w e <;>
      simp [perm, side, toSide, code, hr]

/-- The identity is a branching of the gluing. -/
theorem perm_lt_perm_iff (f : Face w) {b c : Fin 4} (hb : b ≠ (side w (f, false)).2)
    (hc : c ≠ (side w (f, false)).2) : perm w f b < perm w f c ↔ b < c := by
  rw [← (strictMono_code w (side w (f, true)).1).lt_iff_lt, code_perm w f hb, code_perm w f hc,
    (strictMono_code w _).lt_iff_lt]

end QuantumHyperbolic.BraidComplex

end
