/-
The rim of a face and the parities of ends below a point.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.GridState
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.SlotRank

/-!
# The rim of a face and the parities of ends below a point

The crossings of a face lie on its rim side after side, on each side in the order of the slots.
So whether two ends of chords are on one side of a third chord is a parity of ends below them.

## Main results

* `NormalSurfaces.Haken.Naming.Regluing.sameSide_rimPlace`: chords that do not cross.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming.Regluing

variable {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}
  {u : τ → Fin 4 → ZMod 2} (R : N.Regluing u)

/-- The side `s` of the face `a` of the tetrahedron `t`, as a column. -/
def sideColumn (t : τ) (a : Fin 4) (s : Fin 3) : Column τ :=
  ⟨⟨(t, a.succAbove s, a.succAbove (s + 1)),
    (by decide : ∀ (a : Fin 4) (s : Fin 3), a.succAbove s ≠ a.succAbove (s + 1)) a s⟩, a,
    (Fin.succAbove_ne _ _).symm, (Fin.succAbove_ne _ _).symm⟩

/-- A point of a face is on one of its sides. -/
theorem exists_side {n : R.Node} {t : τ} {a : Fin 4} (ht : n.1.2.tetrahedron = t)
    (ha : n.1.2.face = a) : ∃ s : Fin 3, R.InColumn (sideColumn t a s) n := by
  subst ht ha
  obtain ⟨s, e | e⟩ := (by decide : ∀ a p q : Fin 4, p ≠ q → a ≠ p → a ≠ q → ∃ s : Fin 3,
      (a.succAbove s = p ∧ a.succAbove (s + 1) = q) ∨
        (a.succAbove s = q ∧ a.succAbove (s + 1) = p)) n.1.2.face n.1.2.corner n.1.2.far
    n.1.2.corner_ne_far n.1.2.face_ne_corner n.1.2.face_ne_far
  · exact ⟨s, Or.inl (Column.ext (Subtype.ext (Prod.ext rfl (Prod.ext e.1.symm e.2.symm))) rfl)⟩
  · exact ⟨s, Or.inr (Column.ext (Subtype.ext (Prod.ext rfl (Prod.ext e.2.symm e.1.symm))) rfl)⟩

/-- A point is on one side of a face only. -/
theorem eq_of_inColumn_sideColumn {k : R.Node} {t : τ} {a : Fin 4} {s s' : Fin 3}
    (hs : R.InColumn (sideColumn t a s) k) (hs' : R.InColumn (sideColumn t a s') k) : s = s' := by
  have key : ∀ (a : Fin 4) (s s' : Fin 3),
      (a.succAbove s = a.succAbove s' ∧ a.succAbove (s + 1) = a.succAbove (s' + 1)) ∨
        (a.succAbove s = a.succAbove (s' + 1) ∧ a.succAbove (s + 1) = a.succAbove s') →
      s = s' := by decide
  refine key a s s' ?_
  rcases hs with hs | hs <;> rcases hs' with hs' | hs' <;>
    have h := congrArg (fun D : Column τ => D.edge.1.2) (hs.symm.trans hs')
  all_goals simp only [sideColumn, Column.reverse, OrientedEdge.reverse, Prod.mk.injEq] at h
  exacts [Or.inl h, Or.inr h, Or.inr ⟨h.2, h.1⟩, Or.inl ⟨h.2, h.1⟩]

/-- The columns of a face are its sides, read from either end. -/
theorem exists_sideColumn_eq {t : τ} {a : Fin 4} {C : Column τ} (hCt : C.edge.1.1 = t)
    (hCa : C.face = a) : ∃ s, C = sideColumn t a s ∨ C = (sideColumn t a s).reverse := by
  obtain ⟨s, e' | e'⟩ := (by decide : ∀ a p q : Fin 4, p ≠ q → a ≠ p → a ≠ q → ∃ s : Fin 3,
      (a.succAbove s = p ∧ a.succAbove (s + 1) = q) ∨
        (a.succAbove s = q ∧ a.succAbove (s + 1) = p)) a C.edge.1.2.1 C.edge.1.2.2
    C.edge.2 (hCa ▸ C.face_ne_fst) (hCa ▸ C.face_ne_snd)
  · exact ⟨s, Or.inl (Column.ext (Subtype.ext (Prod.ext hCt (Prod.ext e'.1.symm e'.2.symm))) hCa)⟩
  · exact ⟨s, Or.inr (Column.ext (Subtype.ext (Prod.ext hCt (Prod.ext e'.2.symm e'.1.symm))) hCa)⟩

/-- The ends in a whole column are those seen from the other end. -/
theorem endsBelow_reverse (hu : IsVertexColour g x u) (e : Perm R.Node) (n : R.Node)
    (C : Column τ) :
    R.endsBelow e n C.reverse (3 * edgeCount x C.edge) =
      R.endsBelow e n C (3 * edgeCount x C.edge) := by
  have hw : edgeCount x C.reverse.edge = edgeCount x C.edge := edgeCount_reverse x C.edge
  have key : ∀ k, (R.InColumn C.reverse k ∧ R.slotIn C.reverse k < 3 * edgeCount x C.edge) ↔
      R.InColumn C k ∧ R.slotIn C k < 3 * edgeCount x C.edge := fun k =>
    ⟨fun hk => ⟨hk.1.reverse, R.slotIn_lt hu hk.1.reverse⟩,
      fun hk => ⟨hk.1.reverse, hw ▸ R.slotIn_lt hu hk.1.reverse⟩⟩
  classical
  simp only [endsBelow, key]

/-- The ends below a point from the two ends of its column are all the ends in the column, but
the point. -/
theorem endsBelow_reverse_add (hu : IsVertexColour g x u) {e : Perm R.Node} {n k : R.Node}
    {C : Column τ} (hk : R.InColumn C k) (hkn : k ≠ n) (hke : k ≠ e n) :
    R.endsBelow e n C.reverse (R.slotIn C.reverse k) + R.endsBelow e n C (R.slotIn C k) =
      R.endsBelow e n C (3 * edgeCount x C.edge) := by
  classical
  unfold endsBelow
  have key : ∀ j, j ≠ k →
      ((if R.InColumn C.reverse j ∧ R.slotIn C.reverse j < R.slotIn C.reverse k then 1
          else 0) : ZMod 2) +
        (if R.InColumn C j ∧ R.slotIn C j < R.slotIn C k then 1 else 0) =
      if R.InColumn C j ∧ R.slotIn C j < 3 * edgeCount x C.edge then 1 else 0 := by
    intro j hjk
    by_cases hj : R.InColumn C j
    · have e1 := R.slotIn_reverse hj
      have e2 := R.slotIn_reverse hk
      have e3 : R.slotIn C j ≠ R.slotIn C k := fun e' => hjk (R.eq_of_slotIn hu hj hk e')
      have e4 := R.slotIn_lt hu hj
      rcases lt_or_gt_of_ne e3 with h | h
      · rw [if_neg (by omega), if_pos ⟨hj, h⟩, if_pos ⟨hj, e4⟩, zero_add]
      · rw [if_pos ⟨hj.reverse, by omega⟩, if_neg (by omega), if_pos ⟨hj, e4⟩, add_zero]
    · rw [if_neg fun hc => hj hc.1.reverse, if_neg fun hc => hj hc.1,
        if_neg fun hc => hj hc.1, add_zero]
  rw [← key n hkn.symm, ← key (e n) hke.symm]
  abel

variable [Finite τ]

/-- On the rim the sides come one after another, each in the order of the slots. -/
theorem rimPlace_lt_iff {M : ℕ} {Q : State g M} {E : R.Node ≃ Q.Crossing}
    (hE : ∀ (C : Column τ) (n : R.Node), R.InColumn C n →
      (E n).tetrahedron = C.edge.1.1 ∧ (E n).face = C.face ∧
        (E n).OnEdge C.edge.1.2.1 C.edge.1.2.2 ∧
          (E n).switchIndex C.edge.1.2.1 C.edge.1.2.2 = R.rank C n)
    {t : τ} {a : Fin 4} {i s : Fin 3} {j k : R.Node} (hj : R.InColumn (sideColumn t a i) j)
    (hk : R.InColumn (sideColumn t a s) k) :
    (E j).rimPlace < (E k).rimPlace ↔ (i : ℕ) < s ∨
      i = s ∧ R.slotIn (sideColumn t a s) j < R.slotIn (sideColumn t a s) k := by
  have hplace : ∀ (s : Fin 3) k, R.InColumn (sideColumn t a s) k → ∃ pos < M + 1,
      (E k).rimPlace = (M + 1) * (s : ℕ) + pos ∧ pos = (E k).position (a.succAbove (s + 1)) := by
    intro s k hk
    obtain ⟨-, e2, e3, -⟩ := hE _ k hk
    refine ⟨_, ?_, ?_, rfl⟩
    · have h₁ := e3.step
      have h₂ := (E k).near.le_succ (a.succAbove (s + 1))
      have h₃ := (E k).far.le_succ (a.succAbove (s + 1))
      show min _ _ < _
      change (E k).near.1 (a.succAbove (s + 1)) = (E k).far.1 (a.succAbove (s + 1)) + 1 ∨
        (E k).far.1 (a.succAbove (s + 1)) = (E k).near.1 (a.succAbove (s + 1)) + 1 at h₁
      omega
    · have e2' : (E k).face = a := e2
      rw [State.Crossing.rimPlace_eq (s := s) (by rw [e2']; exact e3), e2']
  obtain ⟨pj, hpj, ej, rfl⟩ := hplace i j hj
  obtain ⟨pk, hpk, ek, rfl⟩ := hplace s k hk
  rw [ej, ek]
  rcases lt_trichotomy (i : ℕ) s with h | h | h
  · refine iff_of_true ?_ (Or.inl h)
    nlinarith [Nat.mul_le_mul_left (M + 1) h]
  · obtain rfl : i = s := Fin.ext h
    obtain ⟨f1, -, f3, f4⟩ := hE _ j hj
    obtain ⟨g1, -, -, g4⟩ := hE _ k hk
    have hpos := f3.position_lt_iff (ψ := E k) (f1.trans g1.symm)
    rw [f4, g4, R.rank_lt_iff hj hk] at hpos
    simp only [add_lt_add_iff_left, lt_irrefl, false_or, true_and]
    exact hpos
  · refine iff_of_false (fun h' => ?_) (by omega)
    nlinarith [Nat.mul_le_mul_left (M + 1) h]

/-- The parities of the ends before two corners add up to the ends on the side between them. -/
private theorem sum_corner_parity : ∀ s₁ s₂ s : Fin 3,
    (((if (s₁ : ℕ) < s then 1 else 0) + if (s₂ : ℕ) < s then 1 else 0) +
      ((if (s₁ : ℕ) < (s + 1 : Fin 3) then 1 else 0) +
        if (s₂ : ℕ) < (s + 1 : Fin 3) then 1 else 0) : ZMod 2) =
    (if s₁ = s then 1 else 0) + if s₂ = s then 1 else 0 := by
  decide

/-- **Chords that do not cross among the crossings**: from the parities of the ends of one chord
below the ends of another. -/
theorem sameSide_rimPlace (hu : IsVertexColour g x u) {M : ℕ} (Q : State g M)
    (E : R.Node ≃ Q.Crossing)
    (hE : ∀ (C : Column τ) (n : R.Node), R.InColumn C n →
      (E n).tetrahedron = C.edge.1.1 ∧ (E n).face = C.face ∧
        (E n).OnEdge C.edge.1.2.1 C.edge.1.2.2 ∧
          (E n).switchIndex C.edge.1.2.1 C.edge.1.2.2 = R.rank C n)
    {e : Perm R.Node} (he : R.IsPairing e) {n m : R.Node}
    (ht : m.1.2.tetrahedron = n.1.2.tetrahedron) (hf : m.1.2.face = n.1.2.face)
    (hmn : m ≠ n) (hme : m ≠ e n)
    (hsep : ∀ β : Fin 4 → ZMod 2, (∀ C : Column τ, C.edge.1.1 = n.1.2.tetrahedron →
        C.face = n.1.2.face →
        β C.edge.1.2.1 + β C.edge.1.2.2 = R.endsBelow e n C (3 * edgeCount x C.edge)) →
      β m.1.2.corner + R.endsBelow e n (flagColumn m.1.2) (R.slot m) =
        β (e m).1.2.corner + R.endsBelow e n (flagColumn (e m).1.2) (R.slot (e m))) :
    SameSide (E n).rimPlace (E (e n)).rimPlace (E m).rimPlace (E (e m)).rimPlace := by
  classical
  let t := n.1.2.tetrahedron
  let a := n.1.2.face
  let side : Fin 3 → Column τ := sideColumn t a
  have hside : ∀ k : R.Node, k.1.2.tetrahedron = t → k.1.2.face = a →
      ∃ s, R.InColumn (side s) k := fun k hk hk' => R.exists_side hk hk'
  have huniq : ∀ k s s', R.InColumn (side s) k → R.InColumn (side s') k → s = s' :=
    fun k s s' hs hs' => R.eq_of_inColumn_sideColumn hs hs'
  obtain ⟨s₁, h₁⟩ := hside n rfl rfl
  obtain ⟨s₂, h₂⟩ := hside (e n) (he.face_eq R n).1 (he.face_eq R n).2
  let β : Fin 4 → ZMod 2 := fun b =>
    if b = a.succAbove 1 then (if (s₁ : ℕ) < 1 then 1 else 0) + if (s₂ : ℕ) < 1 then 1 else 0
    else if b = a.succAbove 2 then (if (s₁ : ℕ) < 2 then 1 else 0) + if (s₂ : ℕ) < 2 then 1 else 0
    else 0
  have hβ : ∀ s : Fin 3, β (a.succAbove s) =
      (if (s₁ : ℕ) < s then 1 else 0) + if (s₂ : ℕ) < s then 1 else 0 := by
    intro s
    fin_cases s <;>
      simp [β, Fin.succAbove_right_injective.eq_iff]
  have hall : ∀ s, R.endsBelow e n (side s) (3 * edgeCount x (side s).edge) =
      (if s₁ = s then 1 else 0) + if s₂ = s then 1 else 0 := by
    intro s
    unfold endsBelow
    congr 1
    · by_cases hs : s₁ = s
      · subst hs
        rw [if_pos rfl, if_pos ⟨h₁, R.slotIn_lt hu h₁⟩]
      · rw [if_neg hs, if_neg fun hc => hs (huniq n _ _ h₁ hc.1)]
    · by_cases hs : s₂ = s
      · subst hs
        rw [if_pos rfl, if_pos ⟨h₂, R.slotIn_lt hu h₂⟩]
      · rw [if_neg hs, if_neg fun hc => hs (huniq _ _ _ h₂ hc.1)]
  have hsum : ∀ s : Fin 3, β (a.succAbove s) + β (a.succAbove (s + 1)) =
      R.endsBelow e n (side s) (3 * edgeCount x (side s).edge) := fun s => by
    rw [hβ, hβ, hall]
    exact sum_corner_parity s₁ s₂ s
  have hkey := hsep β fun C hCt hCa => by
    obtain ⟨s, rfl | rfl⟩ := exists_sideColumn_eq hCt hCa
    · exact hsum s
    · refine ((add_comm _ _).trans (hsum s)).trans ?_
      rw [← R.endsBelow_reverse hu,
        show edgeCount x (side s).reverse.edge = edgeCount x (side s).edge from
          edgeCount_reverse x (side s).edge]
  -- the parity below a third end
  have hbefore : ∀ k, k.1.2.tetrahedron = t → k.1.2.face = a → k ≠ n → k ≠ e n →
      ((if (E n).rimPlace < (E k).rimPlace then 1 else 0) +
        if (E (e n)).rimPlace < (E k).rimPlace then 1 else 0 : ZMod 2) =
      β k.1.2.corner + R.endsBelow e n (flagColumn k.1.2) (R.slot k) := by
    intro k hk hk' hkn hke
    obtain ⟨s, hs⟩ := hside k hk hk'
    have hone : ∀ (i : Fin 3) j, R.InColumn (side i) j →
        ((if (E j).rimPlace < (E k).rimPlace then 1 else 0) : ZMod 2) =
          (if (i : ℕ) < s then 1 else 0) +
            if R.InColumn (side s) j ∧ R.slotIn (side s) j < R.slotIn (side s) k then 1 else 0 := by
      intro i j hj
      simp only [R.rimPlace_lt_iff hE hj hs]
      by_cases hi : i = s
      · subst hi
        simp only [side] at hj ⊢
        simp [hj]
      · have hn' : ¬ R.InColumn (side s) j := fun hc => hi (huniq j _ _ hj hc)
        simp [hi, hn']
    rw [hone s₁ n h₁, hone s₂ (e n) h₂, add_add_add_comm, ← hβ]
    change β (a.succAbove s) + R.endsBelow e n (side s) (R.slotIn (side s) k) = _
    rcases hs with hs' | hs'
    · have hc : k.1.2.corner = a.succAbove s :=
        congrArg (fun D : Column τ => D.edge.1.2.1) hs'
      rw [hc, hs', slotIn, if_pos hs']
    · have hc : k.1.2.corner = a.succAbove (s + 1) :=
        congrArg (fun D : Column τ => D.edge.1.2.1) hs'
      have hslot : R.slot k = R.slotIn (side s).reverse k := by rw [slotIn, if_pos hs']
      have hk₀ : R.InColumn (side s) k := Or.inr hs'
      rw [hc, hs', hslot]
      have hsplit := R.endsBelow_reverse_add hu (e := e) hk₀ hkn hke
      exact (by decide : ∀ b b' x y z : ZMod 2, b + b' = z → y + x = z → b + x = b' + y) _ _ _ _ _
        (hsum s) hsplit
  have hen : e m ≠ n := fun h => hme (by rw [← h, he.invol])
  have hee : e m ≠ e n := fun h => hmn (e.injective h)
  exact sameSide_of_parity ((hbefore m ht hf hmn hme).trans (hkey.trans
    (hbefore (e m) ((he.face_eq R m).1.trans ht) ((he.face_eq R m).2.trans hf) hen hee).symm))

end NormalSurfaces.Haken.Naming.Regluing
