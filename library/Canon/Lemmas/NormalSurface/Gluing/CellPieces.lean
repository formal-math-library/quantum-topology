/-
The pieces as polygons of the flags of the cells.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellFlags
import Canon.Lemmas.NormalSurface.Gluing.Coorientation
import Canon.Lemmas.NormalSurface.Gluing.PieceArcs

/-!
# The polygons of the flags

Every flag of compatible coordinates lies on one piece.  Changing the end and changing the face
at the end keep the piece and join any two of its flags, when a tetrahedron has at most one
octagon of each type.  So the polygons of the flags are the pieces
(`TetrahedralGluing.numCircles_endPerm_sidePerm`), and connected coordinates have connected flags
(`TetrahedralGluing.IsConnectedCoordinates.isConnected`).

This file contains lemmas and auxiliary definitions only.
-/

open Equiv StateCircles

namespace NormalSurface

open TetrahedralGluing

/-- The seat of a flag at its piece: the face, the corner and the far corner. -/
abbrev FlagSeat : Type := Fin 4 × Fin 4 × Fin 4

/-- A seat at a piece of type `k`. -/
def IsFlagSeat (k : Fin 10) (s : FlagSeat) : Prop :=
  s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2 ∧ arcNumber k s.1 s.2.1 = 1

instance (k : Fin 10) (s : FlagSeat) : Decidable (IsFlagSeat k s) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The seat at the other end of the arc. -/
def endSeat (s : FlagSeat) : FlagSeat :=
  (s.1, s.2.1, fourthCorner s.1 s.2.1 s.2.2)

/-- The seat in the other face at the end. -/
def sideSeat (k : Fin 10) (s : FlagSeat) : FlagSeat :=
  if arcNumber k (fourthCorner s.1 s.2.1 s.2.2) s.2.1 = 1 then
    (fourthCorner s.1 s.2.1 s.2.2, s.2.1, s.2.2)
  else (fourthCorner s.1 s.2.1 s.2.2, s.2.2, s.2.1)

/-- The arc of a piece that continues it round a point. -/
theorem arcNumber_fourthCorner : ∀ (k : Fin 10) (a b e : Fin 4), a ≠ b → a ≠ e → b ≠ e →
    arcNumber k a b = 1 →
      arcNumber k (fourthCorner a b e) b = 1 ∨
        arcNumber k (fourthCorner a b e) b = 0 ∧ arcNumber k (fourthCorner a b e) e = 1 ∧
          4 ≤ k.val ∧ arcNumber k a e = 0 ∧
          (k.val < 7 → layerReversal k b ≠ layerReversal k e) := by
  decide +kernel

/-- The seats of a piece are joined, the first seat being fixed before the second one varies:
the order in which the check by evaluation is cheap. -/
private theorem exists_iterate_seat_aux : ∀ (k : Fin 10) (s : FlagSeat), IsFlagSeat k s →
    ∀ s' : FlagSeat, IsFlagSeat k s' →
    ∃ n : Fin 8, (fun z => sideSeat k (endSeat z))^[n.val] s = s' ∨
      (fun z => sideSeat k (endSeat z))^[n.val] (endSeat s) = s' := by
  decide +kernel

/-- The seats of a piece are joined. -/
theorem exists_iterate_seat (k : Fin 10) (s s' : FlagSeat) (h : IsFlagSeat k s)
    (h' : IsFlagSeat k s') :
    ∃ n : Fin 8, (fun z => sideSeat k (endSeat z))^[n.val] s = s' ∨
      (fun z => sideSeat k (endSeat z))^[n.val] (endSeat s) = s' :=
  exists_iterate_seat_aux k s h s' h'

/-- Every piece has a seat. -/
theorem exists_isFlagSeat : ∀ k : Fin 10, ∃ s, IsFlagSeat k s := by
  decide +kernel

variable {τ : Type} {x : τ × Fin 10 → ℕ}

namespace CellFlag

variable (hc : IsCompatible x)

/-- The piece of a flag. -/
noncomputable def pieceOf (φ : CellFlag x) : τ × Fin 10 × ℕ :=
  (hc.exists_isPieceArc φ.index_lt).choose

/-- The piece of a flag has its arc. -/
theorem pieceOf_spec (φ : CellFlag x) :
    (φ.pieceOf hc).1 = φ.tetrahedron ∧
      IsPieceArc x (φ.pieceOf hc) φ.face φ.corner φ.index :=
  (hc.exists_isPieceArc φ.index_lt).choose_spec

/-- A piece with the arc is the piece of the flag. -/
theorem eq_pieceOf (φ : CellFlag x) {p : τ × Fin 10 × ℕ} (ht : p.1 = φ.tetrahedron)
    (hp : IsPieceArc x p φ.face φ.corner φ.index) : p = φ.pieceOf hc :=
  hc.isPieceArc_inj hp (φ.pieceOf_spec hc).2 (ht.trans (φ.pieceOf_spec hc).1.symm)

/-- The seat of a flag. -/
def seat (φ : CellFlag x) : FlagSeat :=
  (φ.face, φ.corner, φ.far)

/-- The seat of a flag is one of its piece. -/
theorem isFlagSeat_seat (φ : CellFlag x) : IsFlagSeat (φ.pieceOf hc).2.1 φ.seat :=
  ⟨φ.face_ne_corner, φ.face_ne_far, φ.corner_ne_far, (φ.pieceOf_spec hc).2.2.1⟩

/-- A flag is told by its piece and its seat. -/
theorem eq_of_pieceOf {φ ψ : CellFlag x} (hp : φ.pieceOf hc = ψ.pieceOf hc)
    (hs : φ.seat = ψ.seat) : φ = ψ := by
  obtain ⟨h1, h2⟩ := φ.pieceOf_spec hc
  obtain ⟨k1, k2⟩ := ψ.pieceOf_spec hc
  simp only [seat, Prod.mk.injEq] at hs
  refine CellFlag.ext (h1.symm.trans ((congrArg Prod.fst hp).trans k1)) hs.1 hs.2.1 hs.2.2 ?_
  rw [← h2.2.2, ← k2.2.2, hp, hs.2.1]

/-- Every seat of a piece has a flag. -/
theorem exists_flag {p : τ × Fin 10 × ℕ} (hp : p.2.2 < x (p.1, p.2.1)) {s : FlagSeat}
    (hs : IsFlagSeat p.2.1 s) : ∃ φ : CellFlag x, φ.pieceOf hc = p ∧ φ.seat = s := by
  have ha : IsPieceArc x p s.1 s.2.1 (pieceLayer x p.1 p.2.1 p.2.2 s.2.1) := ⟨hp, hs.2.2.2, rfl⟩
  exact ⟨⟨p.1, s.1, s.2.1, s.2.2, _, hs.1, hs.2.1, hs.2.2.1, ha.lt_arcSum⟩,
    ((CellFlag.mk p.1 s.1 s.2.1 s.2.2 _ hs.1 hs.2.1 hs.2.2.1 ha.lt_arcSum).eq_pieceOf hc rfl
      ha).symm, rfl⟩

/-- Changing the end keeps the piece. -/
theorem endPerm_pieceOf (φ : CellFlag x) :
    (endPerm x φ).pieceOf hc = φ.pieceOf hc ∧ (endPerm x φ).seat = endSeat φ.seat :=
  ⟨((endPerm x φ).eq_pieceOf hc (φ.pieceOf_spec hc).1 (φ.pieceOf_spec hc).2).symm, rfl⟩

end CellFlag

/-- In a tetrahedron with a square or octagon, the arcs at a corner are the triangles there and
the pieces of that type with an arc there. -/
theorem arcSum_of_isMiddleType (hc : IsCompatible x) {t : τ} {k : Fin 10} (hk : IsMiddleType k)
    (hpos : 0 < x (t, k)) {a u : Fin 4} (hu : a ≠ u) :
    arcSum x (t, a) u = x (t, u.castLE (by norm_num)) + arcNumber k a u * x (t, k) := by
  have hne : u.castLE (by norm_num) ≠ k := fun e => by
    have := congrArg Fin.val e
    simp only [Fin.val_castLE] at this
    unfold IsMiddleType at hk
    omega
  rw [arcSum, ← Finset.sum_subset (Finset.subset_univ {u.castLE (by norm_num), k})]
  · rw [Finset.sum_pair hne, arcNumber_corner hu, one_mul]
  · intro l _ hl
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    by_contra hmul
    have hl1 : arcNumber l a u = 1 := le_antisymm (arcNumber_le_one _ _ _)
      (Nat.one_le_iff_ne_zero.2 (left_ne_zero_of_mul hmul))
    have hlm : IsMiddleType l :=
      (eq_or_isMiddleType_of_arcNumber hl1).resolve_left fun e => hl.1 (Fin.ext e)
    rcases hc t k l hk hlm (Ne.symm hl.2) with e | e
    · omega
    · exact hmul (by simp [e])

/-- Where a piece crosses an edge once, its numbers from the two ends add up to all the points. -/
theorem pieceLayer_add_pieceLayer (hc : IsCompatible x)
    (hoct : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1) {t : τ} {k : Fin 10} {j : ℕ} {a b e : Fin 4}
    (hk : 4 ≤ k.val) (hj : j < x (t, k)) (hab : arcNumber k a b = 1) (hae : a ≠ e)
    (h0 : arcNumber k a e = 0) (hrev : k.val < 7 → layerReversal k b ≠ layerReversal k e) :
    x (t, b.castLE (by norm_num)) ≤ pieceLayer x t k j b ∧
      pieceLayer x t k j b + pieceLayer x t k j e + 1 = arcSum x (t, a) b + arcSum x (t, a) e := by
  have hpos : 0 < x (t, k) := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
  rw [arcSum_of_isMiddleType hc hk hpos (ne_of_arcNumber hab),
    arcSum_of_isMiddleType hc hk hpos hae, hab, h0]
  have hne : ∀ u : Fin 4, k.val ≠ u.val := fun u => by omega
  by_cases hk7 : k.val < 7
  · have hrev' := hrev hk7
    simp only [layerReversal, hne, ne_eq, not_false_eq_true, true_and, hk7] at hrev'
    simp only [pieceLayer, if_neg (hne _), hk7, true_and]
    split_ifs at hrev' ⊢ <;> first | exact absurd rfl hrev' | omega
  · have := hoct t k (not_lt.1 hk7)
    simp only [pieceLayer, if_neg (hne _), hk7, false_and, if_false]
    omega

namespace CellFlag

variable (hc : IsCompatible x) (hoct : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1)
include hoct

/-- Changing the face at the end keeps the piece. -/
theorem sidePerm_pieceOf (φ : CellFlag x) :
    (sidePerm x φ).pieceOf hc = φ.pieceOf hc ∧
      (sidePerm x φ).seat = sideSeat (φ.pieceOf hc).2.1 φ.seat := by
  obtain ⟨⟨t, k, j⟩, ⟨hpt, hj, hab, hl⟩, hp⟩ :
      ∃ p, (p.1 = φ.tetrahedron ∧ IsPieceArc x p φ.face φ.corner φ.index) ∧
        φ.pieceOf hc = p := ⟨_, φ.pieceOf_spec hc, rfl⟩
  rw [hp]
  dsimp only at hpt hj hab hl
  obtain ⟨t', a, b, e, i, hb, he, hbe, hi⟩ := φ
  dsimp only at hpt hab hl hp ⊢
  subst hpt hl
  set d := fourthCorner a b e with hd
  have hdn : d ≠ a ∧ d ≠ b ∧ d ≠ e := fourthCorner_ne a b e hb he hbe
  set o : OrientedEdge τ := ⟨(t, b, e), hbe⟩
  have hio : pieceLayer x t k j b < edgeCount x o := by
    rw [edgeCount_eq x o (c := a) hb he]
    exact lt_of_lt_of_le hi (Nat.le_add_right _ _)
  have hflip : sidePerm x ⟨t, a, b, e, _, hb, he, hbe, hi⟩ =
      flagAt x o d hdn.2.1 hdn.2.2 (pieceLayer x t k j b) hio := rfl
  rcases arcNumber_fourthCorner k a b e hb he hbe hab with h1 | ⟨h1, h2, hk, h0, hrev⟩
  · have harc : IsPieceArc x (t, k, j) d b (pieceLayer x t k j b) := ⟨hj, h1, rfl⟩
    rw [hflip, flagAt_of_lt o d hdn.2.1 hdn.2.2 _ hio harc.lt_arcSum]
    refine ⟨(eq_pieceOf hc _ rfl harc).symm, ?_⟩
    simp [seat, sideSeat, ← hd, hd ▸ h1, o]
  · obtain ⟨hle, hsum⟩ := pieceLayer_add_pieceLayer hc hoct hk hj hab he h0 hrev
    have hnlt : ¬ pieceLayer x t k j b < arcSum x (t, d) b := by
      rw [arcSum_of_isMiddleType hc hk (Nat.lt_of_le_of_lt (Nat.zero_le _) hj) hdn.2.1, h1,
        zero_mul, add_zero]
      omega
    obtain ⟨h', hval⟩ := flagAt_of_not_lt o d hdn.2.1 hdn.2.2 _ hio hnlt
    rw [hflip, hval]
    refine ⟨(eq_pieceOf hc _ rfl ⟨hj, h2, ?_⟩).symm, ?_⟩
    · show pieceLayer x t k j e = oppositeIndex (edgeCount x o) (pieceLayer x t k j b)
      rw [edgeCount_eq x o (c := a) hb he]
      change _ = oppositeIndex (arcSum x (t, a) b + arcSum x (t, a) e) _
      unfold oppositeIndex
      omega
    · simp [seat, sideSeat, ← hd, hd ▸ h1, o]

/-- Two flags of one piece are joined by changes of the end and of the face. -/
theorem circle_of_pieceOf_eq {φ ψ : CellFlag x} (h : φ.pieceOf hc = ψ.pieceOf hc) :
    circleSetoid (endPerm x) (sidePerm x) φ ψ := by
  set f : FlagSeat → FlagSeat := fun z => sideSeat (φ.pieceOf hc).2.1 (endSeat z)
  have key : ∀ (n : ℕ) (χ : CellFlag x), χ.pieceOf hc = φ.pieceOf hc →
      ∃ χ', circleSetoid (endPerm x) (sidePerm x) χ χ' ∧
        χ'.pieceOf hc = φ.pieceOf hc ∧ χ'.seat = f^[n] χ.seat := by
    intro n
    induction n with
    | zero => exact fun χ hχ => ⟨χ, Setoid.refl' _ _, hχ, rfl⟩
    | succ n ih =>
      intro χ hχ
      obtain ⟨χ', h1, h2, h3⟩ := ih χ hχ
      obtain ⟨e1, e2⟩ := χ'.endPerm_pieceOf hc
      obtain ⟨s1, s2⟩ := (endPerm x χ').sidePerm_pieceOf hc hoct
      refine ⟨sidePerm x (endPerm x χ'), Setoid.trans' _ h1 (Setoid.trans' _
        (circleSetoid_left _ _ _) (circleSetoid_right _ _ _)), s1.trans (e1.trans h2), ?_⟩
      rw [s2, e2, e1, h2, h3, Function.iterate_succ_apply']
  obtain ⟨n, hn | hn⟩ := exists_iterate_seat _ φ.seat ψ.seat (φ.isFlagSeat_seat hc)
    (h ▸ ψ.isFlagSeat_seat hc)
  · obtain ⟨χ, h1, h2, h3⟩ := key n φ rfl
    rwa [eq_of_pieceOf hc (h2.trans h) (h3.trans hn)] at h1
  · obtain ⟨χ, h1, h2, h3⟩ := key n (endPerm x φ) (φ.endPerm_pieceOf hc).1
    rw [(φ.endPerm_pieceOf hc).2] at h3
    rw [eq_of_pieceOf hc (h2.trans h) (h3.trans hn)] at h1
    exact Setoid.trans' _ (circleSetoid_left _ _ φ) h1

/-- **The polygons of the flags are the pieces.** -/
theorem circle_iff_pieceOf_eq (φ ψ : CellFlag x) :
    circleSetoid (endPerm x) (sidePerm x) φ ψ ↔ φ.pieceOf hc = ψ.pieceOf hc :=
  ⟨fun h => (circleSetoid_le (r := Setoid.ker (pieceOf hc))
      (fun φ => (φ.endPerm_pieceOf hc).1.symm) fun φ => (φ.sidePerm_pieceOf hc hoct).1.symm) h,
    fun h => circle_of_pieceOf_eq hc hoct h⟩

end CellFlag

end NormalSurface

namespace TetrahedralGluing

open NormalSurface

variable {τ : Type} {x : τ × Fin 10 → ℕ}

/-- **The number of polygons of the flags is the number of pieces.** -/
theorem numCircles_endPerm_sidePerm [Fintype τ] (hc : IsCompatible x)
    (hoct : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1) :
    numCircles (endPerm x) (sidePerm x) = ∑ p, x p := by
  let P : CellFlag x → Σ p : τ × Fin 10, Fin (x p) := fun φ =>
    ⟨((φ.pieceOf hc).1, (φ.pieceOf hc).2.1), ⟨(φ.pieceOf hc).2.2, (φ.pieceOf_spec hc).2.1⟩⟩
  have hP : ∀ φ ψ, P φ = P ψ ↔ φ.pieceOf hc = ψ.pieceOf hc := fun φ ψ =>
    ⟨fun h => congrArg (fun q : Σ p : τ × Fin 10, Fin (x p) => (q.1.1, q.1.2, q.2.val)) h,
      fun h => by
        refine Sigma.ext (by simp only [P, h]) ((Fin.heq_ext_iff ?_).2 (by simp only [P, h]))
        simp only [P, h]⟩
  have hsurj : Function.Surjective P := fun ⟨⟨t, k⟩, j⟩ => by
    obtain ⟨s, hs⟩ := exists_isFlagSeat k
    obtain ⟨φ, hφ, -⟩ := CellFlag.exists_flag hc (p := (t, k, j.val)) j.isLt hs
    exact ⟨φ, Sigma.ext (by simp only [P, hφ])
      ((Fin.heq_ext_iff (by simp only [P, hφ])).2 (by simp only [P, hφ]))⟩
  rw [numCircles, Nat.card_congr (Equiv.ofBijective
      (Quotient.lift P fun φ ψ h =>
        (hP φ ψ).2 ((CellFlag.circle_iff_pieceOf_eq hc hoct φ ψ).1 h))
      ⟨fun u v => Quotient.inductionOn₂ u v fun φ ψ h =>
          Quotient.sound ((CellFlag.circle_iff_pieceOf_eq hc hoct φ ψ).2 ((hP φ ψ).1 h)),
        fun q => ⟨Quotient.mk _ (hsurj q).choose, (hsurj q).choose_spec⟩⟩),
    Nat.card_sigma]
  simp only [Nat.card_fin]

variable {g : TetrahedralGluing τ}

/-- **The flags of connected coordinates are connected.** -/
theorem IsConnectedCoordinates.isConnected (hcon : g.IsConnectedCoordinates x)
    (hc : IsCompatible x) (hoct : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)) :
    FlagSurface.IsConnected (endPerm x) (sidePerm x) (g.sheetPerm hx) := by
  intro φ ψ
  have hpoly : ∀ u v : CellFlag x, u.pieceOf hc = v.pieceOf hc →
      FlagSurface.flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) u v := fun u v h =>
    (le_sup_left : circleSetoid (endPerm x) (sidePerm x) ≤
      FlagSurface.flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx))
      (CellFlag.circle_of_pieceOf_eq hc hoct h)
  suffices ∀ q, Relation.ReflTransGen (g.PiecesAdjacent x) (φ.pieceOf hc) q →
      ∀ χ : CellFlag x, χ.pieceOf hc = q →
        FlagSurface.flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) φ χ from
    this _ (hcon.2 _ _ (φ.pieceOf_spec hc).2.1 (ψ.pieceOf_spec hc).2.1) ψ rfl
  intro q hq
  induction hq with
  | refl => exact fun χ hχ => hpoly φ χ hχ.symm
  | tail _ hadj ih =>
    rename_i p q _
    intro χ hχ
    obtain ⟨a, b, i, hab, hp, hq1, hqa⟩ := hadj
    obtain ⟨he1, he2⟩ := thirdCorner_ne a b
    let u : CellFlag x :=
      ⟨p.1, a, b, thirdCorner a b, i, hab, he1.symm, he2.symm, hp.lt_arcSum⟩
    have hu : u.pieceOf hc = p := (u.eq_pieceOf hc rfl hp).symm
    have hv : (g.sheetPerm hx u).pieceOf hc = q :=
      ((g.sheetPerm hx u).eq_pieceOf hc hq1 hqa).symm
    exact Setoid.trans' _ (ih u hu) (Setoid.trans' _
      (FlagSurface.flagSetoid_apply₂ _ _ _ u) (hpoly _ χ (hv.trans hχ.symm)))

end TetrahedralGluing
