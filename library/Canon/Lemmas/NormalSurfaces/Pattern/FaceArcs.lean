/-
The normal arcs of a state without returning arcs.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellFlags
import Canon.Lemmas.NormalSurfaces.Pattern.EdgeSwitches
import Canon.Lemmas.NormalSurfaces.Pattern.FaceNesting

/-!
# Normal arcs of a state

When no arc of a state returns to the edge on which it starts, the arcs in each face are nested
round its corners: at the corner `b` of the face `a` there are `State.arcCount t a b` of them and
the arc numbered `i` from `b` joins the crossings numbered `i` from `b` on the two edges there
(`NormalSurfaces.State.HasNoReturn.endFlip_onEdge`).  The numbers are the same on both sides of a
face (`NormalSurfaces.State.arcCount_map`).

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface

namespace NormalSurfaces

/-- Half steps round a circle keep the sides of chords: `P` stands for the place between `a` and
its other neighbour. -/
theorem sameSide_halfSteps {K P P' R R' a a' b b' : ℕ} (hP : P < K) (hP' : P' < K) (hR : R < K)
    (hR' : R' < K) (ha : a = P ∨ a = P + 1 ∧ a < K ∨ a = 0 ∧ P + 1 = K)
    (ha' : a' = P' ∨ a' = P' + 1 ∧ a' < K ∨ a' = 0 ∧ P' + 1 = K)
    (hb : b = R ∨ b = R + 1 ∧ b < K ∨ b = 0 ∧ R + 1 = K)
    (hb' : b' = R' ∨ b' = R' + 1 ∧ b' < K ∨ b' = 0 ∧ R' + 1 = K)
    (h₁ : a ≠ b) (h₂ : a ≠ b') (h₃ : a' ≠ b) (h₄ : a' ≠ b') (h₅ : P ≠ R) (h₆ : P ≠ R')
    (h₇ : P' ≠ R) (h₈ : P' ≠ R') (h : SameSide a a' b b') : SameSide P P' R R' := by
  unfold SameSide at *
  omega

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

namespace State

/-- No arc returns to the edge on which it starts. -/
def HasNoReturn (Q : State g N) : Prop :=
  ∀ (φ : Q.Crossing) (p q : Fin 4), φ.OnEdge p q → ¬ φ.endFlip.OnEdge p q

/-- The last corner of a face. -/
def lastCorner (a b : Fin 4) : Fin 4 :=
  fourthCorner a b (thirdCorner a b)

/-- The number of arcs at the corner `b` of the face `a`, from the numbers on the three edges. -/
noncomputable def arcCount (Q : State g N) (t : τ) (a b : Fin 4) : ℕ :=
  if a = b then 0 else
    (Q.switchCount t b (thirdCorner a b) + Q.switchCount t b (lastCorner a b) -
      Q.switchCount t (thirdCorner a b) (lastCorner a b)) / 2

variable {Q : State g N}

namespace Crossing

/-- The edge of a crossing is determined by it. -/
theorem OnEdge.edge_eq {φ : Q.Crossing} {p q p' q' : Fin 4} (h : φ.OnEdge p q)
    (h' : φ.OnEdge p' q') : p' = p ∧ q' = q ∨ p' = q ∧ q' = p := by
  have h₁ := h'.2.1.add_eq h'.1
  have h₂ := h'.2.2.add_eq h'.1
  have h₃ := h'.step
  have hp : p' = p ∨ p' = q := by
    by_contra e
    push Not at e
    have := h.2.1 p' e.1 e.2
    have := h.2.2 p' e.1 e.2
    omega
  have hq : q' = p ∨ q' = q := by
    by_contra e
    push Not at e
    have := h.2.1 q' e.1 e.2
    have := h.2.2 q' e.1 e.2
    omega
  have := h'.1
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp_all

/-- The side of the rim of its face on which a crossing lies. -/
theorem exists_side (φ : Q.Crossing) :
    ∃ s : Fin 3, φ.OnEdge (φ.face.succAbove s) (φ.face.succAbove (s + 1)) := by
  obtain ⟨p, q, h⟩ := φ.exists_onEdge
  have key : ∀ a p q : Fin 4, p ≠ q → a ≠ p → a ≠ q → ∃ s : Fin 3,
      a.succAbove s = p ∧ a.succAbove (s + 1) = q ∨
        a.succAbove s = q ∧ a.succAbove (s + 1) = p := by
    decide
  obtain ⟨s, ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩⟩ := key φ.face p q h.1 h.face_ne.1 h.face_ne.2
  · exact ⟨s, by rw [e₁, e₂]; exact h⟩
  · exact ⟨s, by rw [e₁, e₂]; exact h.symm⟩

/-- The place of a crossing on the rim, by the numbers of its two points. -/
theorem OnEdge.key_side {φ : Q.Crossing} {a : Fin 4} (s : Fin 3)
    (h : φ.OnEdge (a.succAbove s) (a.succAbove (s + 1))) :
    let P := (N + 1) * s.val + φ.position (a.succAbove (s + 1))
    P < 3 * (N + 1) ∧
      (φ.near.key a = P ∨ φ.near.key a = P + 1 ∧ φ.near.key a < 3 * (N + 1) ∨
        φ.near.key a = 0 ∧ P + 1 = 3 * (N + 1)) ∧
      (φ.far.key a = P ∨ φ.far.key a = P + 1 ∧ φ.far.key a < 3 * (N + 1) ∨
        φ.far.key a = 0 ∧ P + 1 = 3 * (N + 1)) := by
  have h₁ := h.2.1.add_eq h.1
  have h₂ := h.2.2.add_eq h.1
  have h₃ := h.step
  have hs : ∀ (a : Fin 4) (s : Fin 3),
      a.succAbove (s + 2) ≠ a.succAbove s ∧ a.succAbove (s + 2) ≠ a.succAbove (s + 1) := by decide
  have h₄ := h.2.1 _ (hs a s).1 (hs a s).2
  have h₅ := h.2.2 _ (hs a s).1 (hs a s).2
  unfold position Point.key Point.rimNumber
  obtain rfl | rfl | rfl := fin3_cases s
  all_goals
    simp only [Fin.isValue, zero_add, Fin.reduceAdd, Fin.val_zero, Fin.val_one, Fin.val_two]
      at h₁ h₂ h₃ h₄ h₅ ⊢
    split_ifs <;> omega

/-- The places of two arcs on the rim of their face do not separate each other. -/
theorem sameSide_places {φ ψ : Q.Crossing} {t : τ} {a : Fin 4} (ht : φ.tetrahedron = t)
    (ha : φ.face = a) (ht' : ψ.tetrahedron = t) (ha' : ψ.face = a) (h₁ : ψ ≠ φ)
    (h₂ : ψ ≠ φ.endFlip) {i i' j j' : Fin 3} (hi : φ.OnEdge (a.succAbove i) (a.succAbove (i + 1)))
    (hi' : φ.endFlip.OnEdge (a.succAbove i') (a.succAbove (i' + 1)))
    (hj : ψ.OnEdge (a.succAbove j) (a.succAbove (j + 1)))
    (hj' : ψ.endFlip.OnEdge (a.succAbove j') (a.succAbove (j' + 1))) {P P' R R' : ℕ}
    (eP : (N + 1) * i.val + φ.position (a.succAbove (i + 1)) = P)
    (eP' : (N + 1) * i'.val + φ.endFlip.position (a.succAbove (i' + 1)) = P')
    (eR : (N + 1) * j.val + ψ.position (a.succAbove (j + 1)) = R)
    (eR' : (N + 1) * j'.val + ψ.endFlip.position (a.succAbove (j' + 1)) = R')
    (d₁ : P ≠ R) (d₂ : P ≠ R') (d₃ : P' ≠ R) (d₄ : P' ≠ R') : SameSide P P' R R' := by
  subst ht ha eP eP' eR eR'
  obtain ⟨hP, hPn, hPf⟩ := hi.key_side i
  obtain ⟨hP', hPn', hPf'⟩ := hi'.key_side i'
  obtain ⟨hR, hRn, hRf⟩ := hj.key_side j
  obtain ⟨hR', hRn', hRf'⟩ := hj'.key_side j'
  obtain ⟨-, -, -, hrx, hdx⟩ := φ.isOtherEnd_endFlip
  obtain ⟨-, -, -, hry, hdy⟩ := ψ.isOtherEnd_endFlip
  rw [ht', ha'] at hry hdy
  set f : τ × Fin 4 := (φ.tetrahedron, φ.face)
  by_cases hn : Q.rel f φ.near ψ.near
  · have hd : ¬ Q.dual.rel f φ.far ψ.far := fun hd =>
      h₂ (IsOtherEnd.endFlip_eq ⟨h₁, ht', ha', hn, hd⟩).symm
    have sep := fun (u : Point N) (hu : Q.dual.rel f φ.far u) (v : Point N)
        (hv : Q.dual.rel f ψ.far v) (e : u.key φ.face = v.key φ.face) =>
      hd (Q.dual.rel_trans _ _ _ _ hu (Point.key_injective (Q.dual.rel_mem' hu).2.1
        (Q.dual.rel_mem' hv).2.1 e ▸ Q.dual.rel_symm _ _ _ hv))
    refine sameSide_halfSteps hP hP' hR hR' hPf hPf' hRf hRf'
      (sep _ (Q.dual.rel_refl _ _ hdx.1 hdx.2.2.1) _ (Q.dual.rel_refl _ _ hdy.1 hdy.2.2.1))
      (sep _ (Q.dual.rel_refl _ _ hdx.1 hdx.2.2.1) _ hdy)
      (sep _ hdx _ (Q.dual.rel_refl _ _ hdy.1 hdy.2.2.1)) (sep _ hdx _ hdy) d₁ d₂ d₃ d₄ ?_
    exact of_not_not fun hs => hd (Q.dual.noncrossing _ _ _ _ _ hdx hdy hs)
  · have sep := fun (u : Point N) (hu : Q.rel f φ.near u) (v : Point N)
        (hv : Q.rel f ψ.near v) (e : u.key φ.face = v.key φ.face) =>
      hn (Q.rel_trans _ _ _ _ hu (Point.key_injective (Q.rel_mem' hu).2.1
        (Q.rel_mem' hv).2.1 e ▸ Q.rel_symm _ _ _ hv))
    have rx := Q.rel_refl f _ (Q.rel_mem' hrx).1 (Q.rel_mem' hrx).2.2.1
    have ry := Q.rel_refl f _ (Q.rel_mem' hry).1 (Q.rel_mem' hry).2.2.1
    refine sameSide_halfSteps hP hP' hR hR' hPn hPn' hRn hRn' (sep _ rx _ ry) (sep _ rx _ hry)
      (sep _ hrx _ ry) (sep _ hrx _ hry) d₁ d₂ d₃ d₄ ?_
    exact of_not_not fun hs => hn (Q.noncrossing _ _ _ _ _ hrx hry hs)

end Crossing

/-- The steps between the sides of a triangle. -/
theorem sideNeighbours : ∀ s : Fin 3,
    s + 1 + 1 = s + 2 ∧ s + 2 + 1 = s ∧ s + 2 ≠ s ∧ s + 1 ≠ s + 2 ∧ s + 1 ≠ s := by
  decide

/-- The crossing on a side of the rim of a face with a given number. -/
theorem exists_sideCrossing (t : τ) (a : Fin 4)
    (x : SidePoint fun s => Q.switchCount t (a.succAbove s) (a.succAbove (s + 1))) :
    ∃ φ : Q.Crossing, φ.tetrahedron = t ∧ φ.face = a ∧
      φ.OnEdge (a.succAbove x.1) (a.succAbove (x.1 + 1)) ∧
      φ.switchIndex (a.succAbove x.1) (a.succAbove (x.1 + 1)) = x.2.val :=
  Q.exists_crossing t
    ((by decide : ∀ (a : Fin 4) (s : Fin 3), a.succAbove s ≠ a.succAbove (s + 1)) a x.1)
    (Fin.succAbove_ne a _).symm (Fin.succAbove_ne a _).symm x.2.isLt

/-- The order of the rim is that of the places round the triangle. -/
theorem place_lt_of_lt {t : τ} {a : Fin 4}
    (F : SidePoint (fun s => Q.switchCount t (a.succAbove s) (a.succAbove (s + 1))) → Q.Crossing)
    (hFt : ∀ x, (F x).tetrahedron = t)
    (hFe : ∀ x, (F x).OnEdge (a.succAbove x.1) (a.succAbove (x.1 + 1)))
    (hFi : ∀ x, (F x).switchIndex (a.succAbove x.1) (a.succAbove (x.1 + 1)) = x.2.val)
    {x y : SidePoint (fun s => Q.switchCount t (a.succAbove s) (a.succAbove (s + 1)))}
    (hlt : (N + 1) * x.1.val + (F x).position (a.succAbove (x.1 + 1)) <
      (N + 1) * y.1.val + (F y).position (a.succAbove (y.1 + 1))) : x.place < y.place := by
  classical
  have hx := (hFe x).isSwitch.le
  have hy := (hFe y).isSwitch.le
  have hxi := hFi x
  have hyi := hFi y
  have hxl : x.2.val < Q.switchCount t (a.succAbove x.1) (a.succAbove (x.1 + 1)) := x.2.isLt
  have hyl : y.2.val < Q.switchCount t (a.succAbove y.1) (a.succAbove (y.1 + 1)) := y.2.isLt
  dsimp only at hlt
  obtain ⟨s, i⟩ := x
  obtain ⟨s', i'⟩ := y
  dsimp only at hx hy hxi hyi hxl hyl hlt
  by_cases hss : s = s'
  · subst hss
    have := Nat.count_strict_mono (p := Q.IsSwitch t (a.succAbove s) (a.succAbove (s + 1)))
      (m := (F ⟨s, i⟩).position (a.succAbove (s + 1)))
      (n := (F ⟨s, i'⟩).position (a.succAbove (s + 1)))
      (by have := (hFe ⟨s, i⟩).isSwitch; rwa [hFt] at this) (by omega)
    simp only [Crossing.switchIndex, switchesBefore, hFt] at hxi hyi
    simp only [SidePoint.place]
    omega
  · have hne : s.val ≠ s'.val := fun e => hss (Fin.ext e)
    obtain rfl | rfl | rfl := fin3_cases s
    all_goals
      obtain rfl | rfl | rfl := fin3_cases s'
      all_goals simp only [Fin.isValue, zero_add, Fin.reduceAdd] at hxl hyl
      all_goals simp [SidePoint.place] at hlt hne hx hy ⊢ <;> omega

/-- The arcs of a face of a state without returns, side by side. -/
theorem HasNoReturn.exists_nested (h : Q.HasNoReturn) (t : τ) (a : Fin 4) :
    ∃ A : Fin 3 → ℕ,
      (∀ s, Q.switchCount t (a.succAbove s) (a.succAbove (s + 1)) = A s + A (s + 1)) ∧
      ∀ (s : Fin 3) (φ : Q.Crossing), φ.tetrahedron = t → φ.face = a →
        φ.OnEdge (a.succAbove s) (a.succAbove (s + 1)) →
        φ.switchIndex (a.succAbove s) (a.succAbove (s + 1)) < A s →
        φ.endFlip.OnEdge (a.succAbove (s + 2)) (a.succAbove s) ∧
          φ.endFlip.switchIndex (a.succAbove s) (a.succAbove (s + 2)) =
            φ.switchIndex (a.succAbove s) (a.succAbove (s + 1)) := by
  classical
  set n := fun s => Q.switchCount t (a.succAbove s) (a.succAbove (s + 1)) with hn
  choose F hFt hFa hFe hFi using fun x : SidePoint n => Q.exists_sideCrossing t a x
  have hF : ∀ (φ : Q.Crossing) (s : Fin 3) (ht : φ.tetrahedron = t), φ.face = a →
      ∀ (he : φ.OnEdge (a.succAbove s) (a.succAbove (s + 1))),
      F ⟨s, ⟨φ.switchIndex (a.succAbove s) (a.succAbove (s + 1)),
        lt_of_lt_of_eq he.switchIndex_lt (by rw [ht])⟩⟩ = φ :=
    fun φ s ht ha he => (hFe _).eq_of_switchIndex he ((hFt _).trans ht.symm)
      ((hFa _).trans ha.symm) (hFi _)
  have hside : ∀ {φ : Q.Crossing} {s s' : Fin 3},
      φ.OnEdge (a.succAbove s) (a.succAbove (s + 1)) →
      φ.OnEdge (a.succAbove s') (a.succAbove (s' + 1)) → s' = s := by
    intro φ s s' hs hs'
    have key : ∀ (a : Fin 4) (s s' : Fin 3),
        (a.succAbove s' = a.succAbove s ∧ a.succAbove (s' + 1) = a.succAbove (s + 1) ∨
          a.succAbove s' = a.succAbove (s + 1) ∧ a.succAbove (s' + 1) = a.succAbove s) →
        s' = s := by decide
    exact key a s s' (hs.edge_eq hs')
  have hinj : ∀ x y, F x = F y → x = y := by
    rintro ⟨s, i⟩ ⟨s', i'⟩ e
    obtain rfl : s = s' := hside (e ▸ hFe ⟨s', i'⟩) (hFe ⟨s, i⟩)
    have h₁ := hFi ⟨s, i⟩
    rw [e, hFi ⟨s, i'⟩] at h₁
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h₁.symm))
  have hend : ∀ x, ∃ y, F y = (F x).endFlip := by
    intro x
    obtain ⟨-, ht, ha, -, -⟩ := (F x).isOtherEnd_endFlip
    obtain ⟨s, hs⟩ := (F x).endFlip.exists_side
    rw [ha, hFa] at hs
    exact ⟨_, hF _ s (ht.trans (hFt x)) (ha.trans (hFa x)) hs⟩
  choose m hm using hend
  let P : SidePoint n → ℕ := fun x =>
    (N + 1) * x.1.val + (F x).position (a.succAbove (x.1 + 1))
  have hmono : ∀ x y, P x < P y → x.place < y.place := fun _ _ => place_lt_of_lt F hFt hFe hFi
  have hPinj : ∀ x y, P x = P y → x = y := by
    intro x y e
    apply hinj
    have hx := (hFe x).isSwitch.le
    have hy := (hFe y).isSwitch.le
    simp only [P] at e
    obtain ⟨s, i⟩ := x
    obtain ⟨s', i'⟩ := y
    dsimp only at hx hy e
    have hs : s = s' := by
      obtain rfl | rfl | rfl := fin3_cases s
      all_goals
        obtain rfl | rfl | rfl := fin3_cases s'
        all_goals simp at e hx hy ⊢ <;> omega
    subst hs
    refine (hFe ⟨s, i⟩).eq_of_switchIndex (hFe ⟨s, i'⟩) ((hFt _).trans (hFt _).symm)
      ((hFa _).trans (hFa _).symm) ?_
    unfold Crossing.switchIndex
    rw [hFt, hFt, Nat.add_left_cancel e]
  have hinv : ∀ x, m (m x) = x := fun x => hinj _ _ (by rw [hm, hm, Crossing.endFlip_endFlip])
  have hsd : ∀ x, (m x).1 ≠ x.1 := by
    intro x e
    refine h (F x) _ _ (hFe x) ?_
    rw [← hm]
    exact e ▸ hFe (m x)
  have hnc : ∀ x y, y ≠ x → y ≠ m x → SameSide x.place (m x).place y.place (m y).place := by
    intro x y hyx hym
    have hmm : m y ≠ x := fun e => hym (by rw [← e, hinv])
    have hmy : m y ≠ m x := fun e => hyx (by rw [← hinv y, e, hinv])
    have H : SameSide (P x) (P (m x)) (P y) (P (m y)) :=
      Crossing.sameSide_places (hFt x) (hFa x) (hFt y) (hFa y) (fun e => hyx (hinj _ _ e))
        (fun e => hym (hinj _ _ (e.trans (hm x).symm))) (hFe x) (hm x ▸ hFe (m x)) (hFe y)
        (hm y ▸ hFe (m y)) rfl (by rw [← hm]) rfl (by rw [← hm])
        (fun e => hyx (hPinj _ _ e).symm) (fun e => hmm (hPinj _ _ e).symm)
        (fun e => hym (hPinj _ _ e).symm) (fun e => hmy (hPinj _ _ e).symm)
    have e : ∀ u v, u.place < v.place ↔ P u < P v := fun u v =>
      ⟨fun hlt => by
        rcases lt_trichotomy (P u) (P v) with e | e | e
        · exact e
        · exact absurd (hPinj _ _ e ▸ hlt) (lt_irrefl _)
        · exact absurd (hmono _ _ e) (not_lt.2 hlt.le), hmono u v⟩
    simpa only [SameSide, e] using H
  obtain ⟨A, hA, hnest⟩ := exists_nested_arcs n m hinv hsd hnc
  refine ⟨A, hA, fun s φ ht ha he hi => ?_⟩
  have hlt : φ.switchIndex (a.succAbove s) (a.succAbove (s + 1)) < n s :=
    lt_of_lt_of_eq he.switchIndex_lt (by rw [ht])
  obtain ⟨h₁, h₂⟩ := hnest s ⟨_, hlt⟩ hi
  have hφ : F (m ⟨s, ⟨_, hlt⟩⟩) = φ.endFlip := by rw [hm, hF φ s ht ha he]
  have hs : s + 2 + 1 = s := (sideSteps s s).2.2.1
  have hedge := hFe (m ⟨s, ⟨_, hlt⟩⟩)
  have hidx := hFi (m ⟨s, ⟨_, hlt⟩⟩)
  rw [hφ] at hedge hidx
  generalize m ⟨s, ⟨_, hlt⟩⟩ = y at h₁ h₂ hedge hidx
  obtain ⟨u, v⟩ := y
  dsimp only at h₁ h₂ hedge hidx
  subst h₁
  simp only [hs] at hedge hidx
  refine ⟨hedge, ?_⟩
  have hrev := hedge.switchIndex_reverse
  have hn' : n (s + 2) = Q.switchCount φ.endFlip.tetrahedron (a.succAbove (s + 2))
      (a.succAbove s) := by
    rw [φ.isOtherEnd_endFlip.2.1, ht]
    simp only [n, hs]
  have hA' := hA (s + 2)
  simp only [n, hs] at h₂ hn' hA'
  omega

/-- Three corners `b`, `c`, `d` of a face have numbers `s`, `s + 1`, `s + 2` round it or
`s`, `s + 2`, `s + 1`. -/
theorem face_corners : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∃ s : Fin 3, a.succAbove s = b ∧ ((a.succAbove (s + 2) = c ∧ a.succAbove (s + 1) = d) ∨
      (a.succAbove (s + 1) = c ∧ a.succAbove (s + 2) = d)) := by
  decide

/-- **The points of an edge are the arcs at its two ends.** -/
theorem HasNoReturn.switchCount_eq (h : Q.HasNoReturn) {t : τ} {a p q : Fin 4} (hpq : p ≠ q)
    (hp : a ≠ p) (hq : a ≠ q) :
    Q.switchCount t p q = Q.arcCount t a p + Q.arcCount t a q := by
  obtain ⟨A, hA, -⟩ := h.exists_nested t a
  have hcount : ∀ b, (hb : a ≠ b) → ∀ s, a.succAbove s = b → Q.arcCount t a b = A s := by
    intro b hb s hs
    have key : ∀ (a : Fin 4) (s : Fin 3),
        thirdCorner a (a.succAbove s) = a.succAbove (s + 1) ∧
          lastCorner a (a.succAbove s) = a.succAbove (s + 2) ∨
        thirdCorner a (a.succAbove s) = a.succAbove (s + 2) ∧
          lastCorner a (a.succAbove s) = a.succAbove (s + 1) := by decide
    subst hs
    have h₁ := hA s
    have h₂ := hA (s + 1)
    have h₃ := hA (s + 2)
    obtain ⟨e₁, e₂, e₃, e₄, -⟩ := sideNeighbours s
    have ne : ∀ i j : Fin 3, i ≠ j → a.succAbove i ≠ a.succAbove j :=
      fun i j hij => Fin.succAbove_right_injective.ne hij
    have c₁ := Q.switchCount_comm (t := t) (ne (s + 2) s e₃)
    have c₂ := Q.switchCount_comm (t := t) (ne (s + 1) (s + 2) e₄)
    rw [e₁] at h₂
    rw [e₂] at h₃
    unfold arcCount
    rw [if_neg hb]
    rcases key a s with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] <;> omega
  obtain ⟨c, hc⟩ := (by decide : ∀ a p q : Fin 4, ∃ c, a ≠ c ∧ p ≠ c ∧ q ≠ c) a p q
  obtain ⟨s, rfl, ⟨-, e⟩ | ⟨e, -⟩⟩ := face_corners a p c q hp hc.1 hq hc.2.1 hpq hc.2.2.symm
  · rw [hcount _ hp s rfl, hcount q hq (s + 1) e, ← e, hA]
  · obtain ⟨s', hs', hs''⟩ : ∃ s' : Fin 3, a.succAbove s' = q ∧
        a.succAbove (s' + 1) = a.succAbove s := by
      have key : ∀ (a c q : Fin 4) (s : Fin 3), a.succAbove (s + 1) = c → a ≠ q →
          a.succAbove s ≠ q → c ≠ q →
          ∃ s' : Fin 3, a.succAbove s' = q ∧ a.succAbove (s' + 1) = a.succAbove s := by decide
      exact key a c q s e hq hpq hc.2.2.symm
    rw [hcount q hq s' hs', hcount _ hp (s' + 1) hs'', ← hs', ← hs'',
      Q.switchCount_comm (Fin.succAbove_right_injective.ne
        (sideNeighbours s').2.2.2.2).symm, hA, add_comm]

/-- **The arc at a corner joins the crossings with one number.** -/
theorem HasNoReturn.endFlip_onEdge (h : Q.HasNoReturn) {φ : Q.Crossing} {b c d : Fin 4}
    (hd : φ.face ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) (he : φ.OnEdge b c)
    (hi : φ.switchIndex b c < Q.arcCount φ.tetrahedron φ.face b) :
    φ.endFlip.OnEdge b d ∧ φ.endFlip.switchIndex b d = φ.switchIndex b c := by
  obtain ⟨s, hb, ⟨hc, hd'⟩ | ⟨hc, hd'⟩⟩ :=
    face_corners φ.face b c d he.face_ne.1 he.face_ne.2 hd he.1 hbd hcd
  all_goals
    obtain ⟨A, hA, hnest⟩ := h.exists_nested φ.tetrahedron φ.face
    have hcount : Q.arcCount φ.tetrahedron φ.face b = A s := by
      have h₁ := h.switchCount_eq (t := φ.tetrahedron) (a := φ.face) hbd he.face_ne.1 hd
      have h₂ := h.switchCount_eq (t := φ.tetrahedron) (a := φ.face) he.1 he.face_ne.1 he.face_ne.2
      have h₃ := h.switchCount_eq (t := φ.tetrahedron) (a := φ.face) hcd he.face_ne.2 hd
      have a₁ := hA s
      have a₂ := hA (s + 1)
      have a₃ := hA (s + 2)
      obtain ⟨e₁, e₂, -⟩ := sideNeighbours s
      have c₁ := Q.switchCount_comm (t := φ.tetrahedron) he.1
      have c₂ := Q.switchCount_comm (t := φ.tetrahedron) hbd
      have c₃ := Q.switchCount_comm (t := φ.tetrahedron) hcd
      rw [e₁] at a₂
      rw [e₂] at a₃
      simp only [hb, hc, hd'] at a₁ a₂ a₃
      omega
  · -- the crossing is on the side before the corner, so it is the other end of one after it
    obtain ⟨ψ, hψt, hψa, hψe, hψi⟩ := Q.exists_crossing φ.tetrahedron (a := φ.face) hbd
      he.face_ne.1 hd (i := φ.switchIndex b c)
      (lt_of_lt_of_le hi (by rw [h.switchCount_eq hbd he.face_ne.1 hd]; omega))
    obtain ⟨h₁, h₂⟩ := hnest s ψ hψt hψa (by rw [hb, hd']; exact hψe)
      (by rw [hb, hd', hψi, ← hcount]; exact hi)
    rw [hb, hd', hc] at h₂
    rw [hb, hc] at h₁
    obtain ⟨-, ht, ha, -, -⟩ := ψ.isOtherEnd_endFlip
    have hψφ : ψ.endFlip = φ := h₁.symm.eq_of_switchIndex he (ht.trans hψt) (ha.trans hψa)
      (h₂.trans hψi)
    rw [← hψφ, Crossing.endFlip_endFlip]
    exact ⟨hψe, by rw [hψφ]; exact hψi⟩
  · have hh := hnest s φ rfl rfl (by rw [hb, hc]; exact he) (by rw [hb, hc, ← hcount]; exact hi)
    rw [hb, hc, hd'] at hh
    exact ⟨hh.1.symm, hh.2⟩

/-- **The two sides of a face have the same arcs.** -/
theorem arcCount_map (f : τ × Fin 4) (b : Fin 4) :
    Q.arcCount (g.partner f).1 (g.partner f).2 (g.vertexMap f b) = Q.arcCount f.1 f.2 b := by
  rw [← g.vertexMap_self f]
  unfold arcCount
  by_cases hb : f.2 = b
  · simp [hb]
  rw [if_neg ((g.vertexMap f).injective.ne hb), if_neg hb]
  have key : ∀ (σ : Equiv.Perm (Fin 4)) (a b : Fin 4), a ≠ b →
      thirdCorner (σ a) (σ b) = σ (thirdCorner a b) ∧ lastCorner (σ a) (σ b) = σ (lastCorner a b) ∨
      thirdCorner (σ a) (σ b) = σ (lastCorner a b) ∧
        lastCorner (σ a) (σ b) = σ (thirdCorner a b) := by decide
  have cs : ∀ a b : Fin 4, a ≠ b → a ≠ thirdCorner a b ∧ a ≠ lastCorner a b ∧
      b ≠ thirdCorner a b ∧ b ≠ lastCorner a b ∧ thirdCorner a b ≠ lastCorner a b := by decide
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := cs f.2 b hb
  have hmap : ∀ {p q}, f.2 ≠ p → f.2 ≠ q →
      Q.switchCount (g.partner f).1 (g.vertexMap f p) (g.vertexMap f q) = Q.switchCount f.1 p q :=
    fun hp hq => Q.switchesBefore_map hp hq _
  have hcomm := Q.switchCount_comm (t := f.1) h₅
  rcases key (g.vertexMap f) f.2 b hb with ⟨e, e'⟩ | ⟨e, e'⟩
  · rw [e, e', hmap hb h₁, hmap hb h₂, hmap h₁ h₂]
  · rw [e, e', hmap hb h₁, hmap hb h₂, hmap h₂ h₁]
    omega

end State

end NormalSurfaces
