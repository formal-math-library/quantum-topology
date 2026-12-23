/-
A summand of the coordinates of a sphere has no Euler characteristic one.
-/
import Canon.Lemmas.Combinatorics.LevelWindows
import Canon.Lemmas.NormalSurface.Gluing.CellPieces
import Canon.Lemmas.NormalSurface.Gluing.Double
import Canon.Lemmas.NormalSurface.Gluing.OrientationParity
import Canon.Lemmas.NormalSurface.Gluing.WeightBound

/-!
# Summands of sphere coordinates

Let connected coordinates `x` of a sphere contain connected coordinates `y` without octagon and
let `z = x - y`.  The orientation parity of the tetrahedra round the edges gives a closed cochain
with values in `ZMod 2`; on the sphere `x` it is exact.  When `y` is coorientable and has Euler
characteristic one, the crossing numbers of `z` give a closed rational cochain, and its primitive
puts every point of `y` at an interval of levels at which it is a point of `x`, a piece of `y`
having a level in common with its arcs.  So the parity is exact on `y`, and the Euler
characteristic is even.  When `y` is not coorientable, its double is a normal sphere, so a vertex
link, which no double is.

## Main results

* `TetrahedralGluing.not_hasEulerCharacteristic_one`.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv StateCircles

namespace NormalSurface

open TetrahedralGluing

variable {τ : Type} {x y : τ × Fin 10 → ℕ}

/-- The face and the edge of a flag. -/
def CellFlag.faceEdge (φ : CellFlag x) : FaceEdge τ :=
  ⟨(φ.tetrahedron, φ.face, φ.corner, φ.far), φ.face_ne_corner, φ.face_ne_far, φ.corner_ne_far⟩

/-- The parities at the two ends of an arc, added. -/
def parityCochain (s : OrientedEdge τ → ZMod 2) (φ : CellFlag x) : ZMod 2 :=
  s φ.edge + s φ.endFlip.edge

/-- The least amount by which the numbering of a piece is shifted by further coordinates `z`: at
the corner `b` the triangles of `z` there come before a square, and so do its squares where the
numbering is reversed. -/
def leastShift (z : τ × Fin 10 → ℕ) (p : τ × Fin 10 × ℕ) (b : Fin 4) : ℤ :=
  if p.2.1.val < 4 then 0
  else z (p.1, b.castLE (by norm_num)) + (layerReversal p.2.1 b).val * (z (p.1, p.2.1) : ℤ)

/-- The least shift stays within the arcs of `z`. -/
theorem leastShift_mem (z : τ × Fin 10 → ℕ) {p : τ × Fin 10 × ℕ} {a b : Fin 4}
    (h : arcNumber p.2.1 a b = 1) :
    0 ≤ leastShift z p b ∧ leastShift z p b ≤ arcSum z (p.1, a) b := by
  unfold leastShift
  split_ifs with hk
  · exact ⟨le_rfl, Int.natCast_nonneg _⟩
  · have h1 := add_le_arcSum (x := z) (t := p.1) (not_lt.1 hk : IsMiddleType p.2.1) h
    rcases (by decide : ∀ r : ZMod 2, r.val = 0 ∨ r.val = 1) (layerReversal p.2.1 b) with e | e <;>
      rw [e] <;> push_cast <;> omega

/-- The least shift read from the other end of an edge that the piece crosses. -/
theorem leastShift_add_leastShift {z : τ × Fin 10 → ℕ} (hc : IsCompatible (y + z))
    {p : τ × Fin 10 × ℕ} (hp : p.2.2 < y (p.1, p.2.1)) (hk : 4 ≤ p.2.1.val) (hk7 : p.2.1.val < 7)
    {a b e : Fin 4} (hab : arcNumber p.2.1 a b = 1) (hbe : b ≠ e) (hae : a ≠ e)
    (h0 : arcNumber p.2.1 a e = 0) (hrev : layerReversal p.2.1 b ≠ layerReversal p.2.1 e) :
    leastShift z p b + leastShift z p e = edgeCount z ⟨(p.1, b, e), hbe⟩ := by
  have hpos : 0 < (y + z) (p.1, p.2.1) := by
    simp only [Pi.add_apply]
    omega
  have hy := arcSum_of_isMiddleType (hc.mono le_self_add) hk (t := p.1) (by omega)
    (ne_of_arcNumber hab)
  have hy' := arcSum_of_isMiddleType (hc.mono le_self_add) hk (t := p.1) (by omega) hae
  have hs := arcSum_of_isMiddleType hc hk hpos (ne_of_arcNumber hab)
  have hs' := arcSum_of_isMiddleType hc hk hpos hae
  rw [arcSum_add, hy, hab, one_mul, one_mul] at hs
  rw [arcSum_add, hy', h0, zero_mul, zero_mul] at hs'
  simp only [Pi.add_apply] at hs hs'
  have hM := edgeCount_eq z ⟨(p.1, b, e), hbe⟩ (ne_of_arcNumber hab) hae
  simp only at hM
  rw [hM]
  simp only [leastShift, show ¬ p.2.1.val < 4 by omega, if_false]
  rcases (by decide : ∀ r r' : ZMod 2, r ≠ r' → r.val = 0 ∧ r'.val = 1 ∨ r.val = 1 ∧ r'.val = 0)
    _ _ hrev with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> push_cast <;> omega

/-- Across an end the potential of the parity changes by the parities at the two ends of the
arc. -/
theorem apply_flagAt_endPerm {s : OrientedEdge τ → ZMod 2} {Q : CellFlag x → ZMod 2}
    (hQ : ∀ ψ, parityCochain s ψ = Q (endPerm x ψ) - Q ψ) (φ : CellFlag y) {n : ℕ}
    (hn : n < edgeCount x φ.edge) (hn' : n < edgeCount x (endPerm y φ).edge)
    (h : n < arcSum x (φ.tetrahedron, φ.face) φ.corner) :
    Q (flagAt x (endPerm y φ).edge (endPerm y φ).face (endPerm y φ).face_ne_corner
        (endPerm y φ).face_ne_far n hn') =
      Q (flagAt x φ.edge φ.face φ.face_ne_corner φ.face_ne_far n hn) + parityCochain s φ := by
  refine (congrArg Q (flagAt_of_lt (x := x) (endPerm y φ).edge (endPerm y φ).face _ _ n hn'
    h)).trans (Eq.trans ?_ (congrArg (Q · + _)
      (flagAt_of_lt (x := x) φ.edge φ.face _ _ n hn h)).symm)
  refine eq_add_of_sub_eq' ?_
  exact (hQ ⟨φ.tetrahedron, φ.face, φ.corner, φ.far, n, φ.face_ne_corner, φ.face_ne_far,
    φ.corner_ne_far, h⟩).symm

/-- The readings at the flag of a point on the other side: the piece is the same, and either the
reading is the same or the edge is read from the other end, where the side is the other one and
the least shifts add up to the crossings of the further coordinates. -/
theorem sidePerm_readings {z : τ × Fin 10 → ℕ} (hc : IsCompatible (y + z)) (hcy : IsCompatible y)
    (ho : ∀ t (k : Fin 10), 7 ≤ k.val → y (t, k) = 0) (φ : CellFlag y) :
    (sidePerm y φ).pieceOf hcy = φ.pieceOf hcy ∧
      ((sidePerm y φ).corner = φ.corner ∧ (sidePerm y φ).edge = φ.edge ∧
          (sidePerm y φ).index = φ.index ∨
        (sidePerm y φ).edge = φ.edge.reverse ∧
          (sidePerm y φ).index = oppositeIndex (edgeCount y φ.edge) φ.index ∧
          layerReversal (φ.pieceOf hcy).2.1 (sidePerm y φ).corner =
            layerReversal (φ.pieceOf hcy).2.1 φ.corner + 1 ∧
          leastShift z (φ.pieceOf hcy) φ.corner +
            leastShift z (φ.pieceOf hcy) (sidePerm y φ).corner = edgeCount z φ.edge) := by
  obtain ⟨hp1, hp2⟩ := φ.pieceOf_spec hcy
  have hq : (sidePerm y φ).pieceOf hcy = φ.pieceOf hcy :=
    (φ.sidePerm_pieceOf hcy fun t k h => (ho t k h).trans_le zero_le_one).1
  refine ⟨hq, ?_⟩
  have harc := ((sidePerm y φ).pieceOf_spec hcy).2.2.1
  rw [hq] at harc
  have hfc := fourthCorner_ne _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far
  rw [sidePerm_apply, CellFlag.sideFlip] at harc ⊢
  by_cases h : φ.index < arcSum y (φ.tetrahedron, fourthCorner φ.face φ.corner φ.far) φ.corner
  · left
    rw [flagAt_of_lt φ.edge _ hfc.2.1 hfc.2.2 φ.index φ.index_lt_edgeCount h]
    exact ⟨rfl, rfl, rfl⟩
  · right
    obtain ⟨h', e⟩ := flagAt_of_not_lt φ.edge _ hfc.2.1 hfc.2.2 φ.index φ.index_lt_edgeCount h
    rw [e] at harc ⊢
    rcases arcNumber_fourthCorner _ _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far
      hp2.2.1 with h1 | ⟨-, -, hk, h0, hr⟩
    · have hlt := IsPieceArc.lt_arcSum (x := y) (p := φ.pieceOf hcy)
        (a := fourthCorner φ.face φ.corner φ.far) (b := φ.corner) (i := φ.index)
        ⟨hp2.1, h1, hp2.2.2⟩
      rw [hp1] at hlt
      exact absurd hlt h
    · have hk7 : (φ.pieceOf hcy).2.1.val < 7 := by
        by_contra hk7
        have := hp2.1
        rw [ho _ _ (not_lt.1 hk7)] at this
        omega
      refine ⟨rfl, rfl, (by decide : ∀ u v : ZMod 2, u ≠ v → v = u + 1) _ _ (hr hk7),
        (leastShift_add_leastShift hc hp2.1 hk hk7 hp2.2.1 φ.corner_ne_far φ.face_ne_far h0
          (hr hk7)).trans ?_⟩
      simp only [hp1]
      rfl

end NormalSurface

namespace TetrahedralGluing

open NormalSurface FlagSurface

variable {τ : Type} (g : TetrahedralGluing τ) {x y z : τ × Fin 10 → ℕ} {s : OrientedEdge τ → ZMod 2}

/-- The parity agrees on the two sides at a point. -/
theorem parity_sideFlip (hs : ∀ o, s o.reverse = s o) (φ : CellFlag x) :
    s φ.sideFlip.edge = s φ.edge := by
  unfold CellFlag.sideFlip flagAt
  split_ifs
  · rfl
  · exact hs φ.edge

/-- The sum of the parities is closed. -/
theorem isClosed_parityCochain (hs : ∀ o, s o.reverse = s o) :
    IsClosed (endPerm x) (sidePerm x) (parityCochain (x := x) s) := by
  refine isClosed_of_exists (P := fun φ => s φ.edge) (fun φ => parity_sideFlip hs φ) fun φ => ?_
  rw [CharTwo.sub_eq_add]
  exact add_comm _ _

/-- The sum of the parities is a cochain. -/
theorem isCochain_parityCochain
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    (ha : ∀ p : FaceEdge τ, s (g.faceAcross p).edge =
      s p.edge + if Perm.sign (g.vertexMap (p.1.1, p.1.2.1)) = 1 then 1 else 0) :
    IsCochain (endPerm x) (g.sheetPerm hx) (parityCochain (x := x) s) := by
  refine ⟨fun φ => ?_, fun φ => ?_⟩
  · have h : φ.endFlip.endFlip = φ := by
      simpa using (g.isFlagSurface hx).invol₀ φ
    simp only [parityCochain, endPerm_apply, h, CharTwo.neg_eq]
    exact add_comm _ _
  · have h : (g.sheetFlip hx φ).endFlip = g.sheetFlip hx φ.endFlip := by
      simpa using (g.isFlagSurface hx).comm φ
    simp only [parityCochain, sheetPerm_apply, h]
    change s (g.faceAcross φ.faceEdge).edge + s (g.faceAcross φ.endFlip.faceEdge).edge = _
    rw [ha, ha]
    change s φ.edge + (if Perm.sign (g.vertexMap (φ.tetrahedron, φ.face)) = 1 then 1 else 0) +
      (s φ.endFlip.edge + if Perm.sign (g.vertexMap (φ.tetrahedron, φ.face)) = 1 then 1 else 0) = _
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]

variable [Fintype τ] (hrev : g.HasNoReversedEdge)
include hrev

/-- On connected coordinates of a sphere the parity is exact. -/
theorem isExact_parityCochain
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)) (hc : IsCompatible x)
    (ho : ∀ t (k : Fin 10), 7 ≤ k.val → x (t, k) ≤ 1) (hcon : g.IsConnectedCoordinates x)
    (hχ : g.HasEulerCharacteristic x 2) (hs : ∀ o, s o.reverse = s o)
    (ha : ∀ p : FaceEdge τ, s (g.faceAcross p).edge =
      s p.edge + if Perm.sign (g.vertexMap (p.1.1, p.1.2.1)) = 1 then 1 else 0) :
    IsExact (endPerm x) (sidePerm x) (g.sheetPerm hx) (parityCochain (x := x) s) :=
  isExact_of_eulerChar_eq_two (g.isFlagSurface hx) (hcon.isConnected hc ho hx)
    (g.isCochain_parityCochain hx ha) (isClosed_parityCochain hs)
    (HasEulerCharacteristic.eq_eulerChar g hx hc ho hrev hχ).symm

omit hrev in
/-- **The parity is exact on a coorientable summand** when closed rational cochains are exact
there and it is exact on the whole. -/
theorem isExact_parityCochain_summand
    (hy : ∀ f b, arcSum y f b = arcSum y (g.partner f) (g.vertexMap f b))
    (hz : ∀ f b, arcSum z f b = arcSum z (g.partner f) (g.vertexMap f b))
    (hc : IsCompatible (y + z)) (ho : ∀ t (k : Fin 10), 7 ≤ k.val → y (t, k) = 0)
    (hco : g.IsCoorientable y)
    (hrat : ∀ w : CellFlag y → ℚ, IsCochain (endPerm y) (g.sheetPerm hy) w →
      IsClosed (endPerm y) (sidePerm y) w → IsExact (endPerm y) (sidePerm y) (g.sheetPerm hy) w)
    (hsum : IsExact (endPerm (y + z)) (sidePerm (y + z))
      (g.sheetPerm (g.arcSum_add_eq_partner hy hz)) (parityCochain (x := y + z) s)) :
    IsExact (endPerm y) (sidePerm y) (g.sheetPerm hy) (parityCochain (x := y) s) := by
  classical
  have hcy : IsCompatible y := hc.mono le_self_add
  have hoy : ∀ t (k : Fin 10), 7 ≤ k.val → y (t, k) ≤ 1 := fun t k h => by rw [ho t k h]; omega
  obtain ⟨ν, hν⟩ := hco
  -- the side read at a flag, the crossings of `z` there, and the least shift
  let r : CellFlag y → ZMod 2 := fun φ =>
    ν (φ.pieceOf hcy) + layerReversal (φ.pieceOf hcy).2.1 φ.corner
  let M : CellFlag y → ℤ := fun φ => edgeCount z φ.edge
  let H : CellFlag y → ℤ := fun φ => arcSum z (φ.tetrahedron, φ.face) φ.corner
  let L₀ : CellFlag y → ℤ := fun φ => leastShift z (φ.pieceOf hcy) φ.corner
  have hend : ∀ φ, r (endPerm y φ) = r φ ∧ L₀ (endPerm y φ) = L₀ φ ∧ H (endPerm y φ) = H φ :=
    fun φ => by
      simp only [r, L₀, H, (φ.endPerm_pieceOf hcy).1]
      exact ⟨rfl, rfl, rfl⟩
  have hflip : ∀ φ : CellFlag y,
      (r (sidePerm y φ) = r φ ∧ L₀ (sidePerm y φ) = L₀ φ ∧ (sidePerm y φ).edge = φ.edge ∧
          (sidePerm y φ).index = φ.index) ∨
        (r (sidePerm y φ) = r φ + 1 ∧ L₀ (sidePerm y φ) = M φ - L₀ φ ∧
          (sidePerm y φ).edge = φ.edge.reverse ∧
          (sidePerm y φ).index = oppositeIndex (edgeCount y φ.edge) φ.index) := by
    intro φ
    simp only [r, L₀, M]
    obtain ⟨e, ⟨e1, e2, e3⟩ | ⟨e2, e3, e1, e4⟩⟩ := sidePerm_readings hc hcy ho φ
    · left
      rw [e, e1]
      exact ⟨rfl, rfl, e2, e3⟩
    · right
      rw [e, e1, ← add_assoc]
      exact ⟨rfl, by omega, e2, e3⟩
  have hMside : ∀ φ, M (sidePerm y φ) = M φ := fun φ => by
    rcases hflip φ with ⟨-, -, e, -⟩ | ⟨-, -, e, -⟩ <;> simp only [M, e, edgeCount_reverse]
  have hsheet : ∀ φ, r (g.sheetPerm hy φ) = r φ ∧ M (g.sheetPerm hy φ) = M φ ∧
      H (g.sheetPerm hy φ) = H φ := fun φ => by
    refine ⟨?_, ?_, congrArg Nat.cast (hz (φ.tetrahedron, φ.face) φ.corner).symm⟩
    · obtain ⟨hp1, hp2⟩ := φ.pieceOf_spec hcy
      obtain ⟨hq1, hq2⟩ := (g.sheetPerm hy φ).pieceOf_spec hcy
      have := hν (φ.pieceOf hcy) ((g.sheetPerm hy φ).pieceOf hcy) φ.face φ.corner φ.index
        φ.face_ne_corner hp2 (by rw [hp1]; exact hq1) (by rw [hp1]; exact hq2)
      simp only [hp1] at this
      exact this.symm
    · exact congrArg Nat.cast (g.edgeCount_eq_of_edgeClass_eq hz (g.edgeClass_sheetFlip hy φ))
  have hr01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  -- the primitive of the crossings of `z`
  let w : CellFlag y → ℤ := fun φ => if r φ = 1 then M (endPerm y φ) - M φ else 0
  let pot : CellFlag y → ℤ := fun φ => if r φ = 0 then L₀ φ else M φ - L₀ φ
  have hpotside : ∀ φ, pot (sidePerm y φ) = pot φ := fun φ => by
    simp only [pot]
    rcases hflip φ with ⟨e1, e2, -, -⟩ | ⟨e1, e2, -, -⟩ <;> rw [e1, e2, hMside]
    rcases hr01 (r φ) with h | h <;> rw [h]
    · rw [if_neg (by decide), if_pos rfl, sub_sub_cancel]
    · rw [if_pos (by decide), if_neg (by decide)]
  have hpotend : ∀ φ, pot (endPerm y φ) = pot φ + w φ := fun φ => by
    obtain ⟨e1, e2, -⟩ := hend φ
    simp only [pot, w]
    rw [e1, e2]
    rcases hr01 (r φ) with h | h <;> rw [h] <;> simp
  obtain ⟨G, hG₁, hG₂, hG⟩ := hrat (fun φ => (w φ : ℚ))
    ⟨fun φ => by
      simp only [w, (hend φ).1, (g.isFlagSurface hy).invol₀]
      split_ifs <;> simp, fun φ => by
      simp only [w, (hsheet φ).1, (hsheet φ).2.1, (g.isFlagSurface hy).comm,
        (hsheet (endPerm y φ)).2.1]⟩
    (isClosed_of_exists (P := fun φ => (pot φ : ℚ)) (fun φ => by rw [hpotside]) fun φ => by
      rw [hpotend]
      push_cast
      ring)
  let P : CellFlag y → ℤ := fun φ => ⌊G φ⌋
  have hP₀ : ∀ φ, P (endPerm y φ) = P φ + w φ := fun φ => by
    show ⌊_⌋ = _
    have h : (w φ : ℚ) = G (endPerm y φ) - G φ := hG φ
    rw [show G (endPerm y φ) = G φ + (w φ : ℚ) by rw [h]; ring, Int.floor_add_intCast]
  have hP₁ : ∀ φ, P (sidePerm y φ) = P φ := fun φ => congrArg Int.floor (hG₁ φ)
  have hP₂ : ∀ φ, P (g.sheetPerm hy φ) = P φ := fun φ => congrArg Int.floor (hG₂ φ)
  obtain ⟨Qx, hQ₁, hQ₂, hQ⟩ := hsum
  have hQc : ∀ {φ ψ}, circleSetoid (sidePerm (y + z))
      (g.sheetPerm (g.arcSum_add_eq_partner hy hz)) φ ψ → Qx φ = Qx ψ := fun e =>
    (circleSetoid_le (r := Setoid.ker Qx) (fun φ => (hQ₁ φ).symm) fun φ => (hQ₂ φ).symm) e
  have hX : ∀ {φ : CellFlag y} {L : ℤ}, 0 ≤ L → L ≤ M φ →
      φ.index + L.toNat < edgeCount (y + z) φ.edge := fun {φ L} h0 h1 => by
    have := φ.index_lt_edgeCount
    rw [edgeCount_add]
    simp only [M] at h1
    omega
  refine isExact_of_levels (g.isFlagSurface hy).invol₀ (g.isFlagSurface hy).comm hrat
    (lo := fun φ => -P φ) (hi := fun φ => M φ - P φ)
    (elo := fun φ => if r φ = 0 then -P φ else M φ - H φ - P φ)
    (ehi := fun φ => if r φ = 0 then H φ - P φ else M φ - P φ)
    (m := fun φ => pot φ - P φ)
    (fun φ => by simp only [hP₁]) (fun φ => by simp only [hP₂])
    (fun φ => by simp only [hP₁, hMside]) (fun φ => by simp only [hP₂, (hsheet φ).2.1])
    (fun φ => ?_) (fun φ => by simp only [hP₂, hsheet φ]) (fun φ => ?_)
    (fun φ => by simp only [hpotend, hP₀, add_sub_add_right_eq_sub])
    (fun φ => by simp only [hpotside, hP₁]) (fun φ => ?_) (fun φ => ?_) (fun φ => ?_) fun lev => ?_
  · obtain ⟨e1, -, e3⟩ := hend φ
    simp only [e1, e3, hP₀, w]
    rcases hr01 (r φ) with h | h <;> simp [h]
    ring
  · obtain ⟨e1, -, e3⟩ := hend φ
    simp only [e1, e3, hP₀, w]
    rcases hr01 (r φ) with h | h <;> simp [h]
    ring
  · have hHM : H φ ≤ M φ :=
      Int.ofNat_le.2 ((Nat.le_add_right _ _).trans
        (edgeCount_eq z φ.edge φ.face_ne_corner φ.face_ne_far).ge)
    rcases hr01 (r φ) with h | h <;> simp [h]
    linarith
  · have hHM : H φ ≤ M φ :=
      Int.ofNat_le.2 ((Nat.le_add_right _ _).trans
        (edgeCount_eq z φ.edge φ.face_ne_corner φ.face_ne_far).ge)
    rcases hr01 (r φ) with h | h <;> simp [h]
    linarith
  · have hL : 0 ≤ L₀ φ ∧ L₀ φ ≤ H φ := by
      simp only [L₀, H]
      rw [← (φ.pieceOf_spec hcy).1]
      exact leastShift_mem z (φ.pieceOf_spec hcy).2.2.1
    rcases hr01 (r φ) with h | h <;> simp [pot, h] <;> constructor <;> linarith
  let L : CellFlag y → ℤ := fun φ => if r φ = 0 then lev + P φ else M φ - (lev + P φ)
  let Q : CellFlag y → ZMod 2 := fun φ =>
    if h : 0 ≤ L φ ∧ L φ ≤ M φ then
      Qx (flagAt (y + z) φ.edge φ.face φ.face_ne_corner φ.face_ne_far (φ.index + (L φ).toNat)
        (hX h.1 h.2))
    else 0
  have hQat : ∀ {o o' : OrientedEdge τ} {c c' : Fin 4} {i i' : ℕ} {hca hcb hca' hcb'}
      {hi : i < edgeCount (y + z) o} {hi' : i' < edgeCount (y + z) o'},
      g.edgeClass o = g.edgeClass o' → i = i' →
        Qx (flagAt (y + z) o c hca hcb i hi) = Qx (flagAt (y + z) o' c' hca' hcb' i' hi') := by
    intro o o' c c' i i' hca hcb hca' hcb' hi hi' e ei
    subst ei
    exact hQc (g.circle_flagAt_of_edgeClass_eq _ e _ _ _ _ i hi hi')
  refine ⟨Q, fun φ h1 h2 => ?_, fun φ h1 h2 => ?_⟩
  · have hrange : ∀ ψ, P ψ = P φ → M ψ = M φ → 0 ≤ L ψ ∧ L ψ ≤ M ψ := fun ψ e1 e2 => by
      simp only [L, e1, e2]
      rcases hr01 (r ψ) with h | h <;> simp [h] <;> constructor <;> linarith
    have hL := hrange φ rfl rfl
    refine ⟨?_, ?_⟩
    · simp only [Q]
      rw [dif_pos (hrange _ (hP₁ φ) (hMside φ)), dif_pos hL]
      rcases hflip φ with ⟨e1, -, e3, e4⟩ | ⟨e1, -, e3, e4⟩
      · refine hQat (by rw [e3]) ?_
        rw [e4]
        simp only [L, e1, hP₁, hMside]
      · have hLψ : L (sidePerm y φ) = M φ - L φ := by
          simp only [L, e1, hP₁, hMside]
          rcases hr01 (r φ) with h | h <;> rw [h] <;> simp [CharTwo.add_self_eq_zero]
        have hw := edgeCount_add y z φ.edge
        have hM : M φ = (edgeCount z φ.edge : ℤ) := rfl
        have := φ.index_lt_edgeCount
        rw [← flagAt_reverse (x := y + z) φ.edge φ.face φ.face_ne_corner φ.face_ne_far
          (φ.index + (L φ).toNat) (hX hL.1 hL.2)]
        refine hQat (by rw [e3]) ?_
        rw [e4, hLψ, hw]
        unfold oppositeIndex
        omega
    · simp only [Q]
      rw [dif_pos (hrange _ (hP₂ φ) (hsheet φ).2.1), dif_pos hL]
      refine hQat (g.edgeClass_sheetFlip hy φ) ?_
      simp only [L, hsheet φ, hP₂]
      rfl
  · have hLH : 0 ≤ L φ ∧ L φ ≤ H φ := by
      rcases hr01 (r φ) with h | h <;> simp [L, h] at h1 h2 ⊢ <;> constructor <;> linarith
    have hle : ∀ ψ : CellFlag y, H ψ ≤ M ψ := fun ψ =>
      Int.ofNat_le.2 ((Nat.le_add_right _ _).trans
        (edgeCount_eq z ψ.edge ψ.face_ne_corner ψ.face_ne_far).ge)
    have hLe : L (endPerm y φ) = L φ := by
      simp only [L, (hend φ).1, hP₀, w]
      rcases hr01 (r φ) with h | h <;> simp [h]
      ring
    have hlt : φ.index + (L φ).toNat < arcSum (y + z) (φ.tetrahedron, φ.face) φ.corner := by
      have := φ.index_lt
      have h3 := hLH.2
      simp only [H] at h3
      rw [arcSum_add]
      omega
    simp only [Q]
    rw [dif_pos ⟨hLe ▸ hLH.1, hLe ▸ hLH.2.trans ((hend φ).2.2 ▸ hle (endPerm y φ))⟩,
      dif_pos ⟨hLH.1, hLH.2.trans (hle φ)⟩]
    simp only [hLe]
    exact apply_flagAt_endPerm hQ φ _ _ hlt

/-- **A coorientable summand of sphere coordinates does not have Euler characteristic one.** -/
theorem not_hasEulerCharacteristic_one_of_isCoorientable
    (hy : ∀ f b, arcSum y f b = arcSum y (g.partner f) (g.vertexMap f b))
    (hz : ∀ f b, arcSum z f b = arcSum z (g.partner f) (g.vertexMap f b))
    (hc : IsCompatible (y + z)) (hox : ∀ t (k : Fin 10), 7 ≤ k.val → (y + z) (t, k) ≤ 1)
    (hcon : g.IsConnectedCoordinates (y + z)) (hχ : g.HasEulerCharacteristic (y + z) 2)
    (ho : ∀ t (k : Fin 10), 7 ≤ k.val → y (t, k) = 0) (hcy : g.IsConnectedCoordinates y)
    (hco : g.IsCoorientable y) : ¬ g.HasEulerCharacteristic y 1 := by
  classical
  intro h1
  obtain ⟨s, hs, ha⟩ := g.exists_edgeParity hrev
  have hcy' : IsCompatible y := hc.mono le_self_add
  have hoy : ∀ t (k : Fin 10), 7 ≤ k.val → y (t, k) ≤ 1 := fun t k h => by rw [ho t k h]; omega
  have hconn := hcy.isConnected hcy' hoy hy
  obtain ⟨R, hR₁, hR₂, hR⟩ := g.isExact_parityCochain_summand hy hz hc ho hco
    (fun _ hw hwc => isExact_rat_of_one_le_eulerChar (g.isFlagSurface hy) hconn hw hwc
      (HasEulerCharacteristic.eq_eulerChar g hy hcy' hoy hrev h1).le)
    (g.isExact_parityCochain hrev (g.arcSum_add_eq_partner hy hz) hc hox hcon hχ hs ha)
  let v : CellFlag y → ZMod 2 := fun φ => R φ + s φ.edge
  have hv : ∀ {φ ψ}, φ.pieceOf hcy' = ψ.pieceOf hcy' → v φ = v ψ := fun e => by
    refine (circleSetoid_le (r := Setoid.ker v) (fun φ => ?_) fun φ => ?_)
      (CellFlag.circle_of_pieceOf_eq hcy' hoy e)
    · show v φ = v (endPerm y φ)
      have h := hR φ
      simp only [parityCochain, endPerm_apply] at h ⊢
      exact (by decide : ∀ a b c d : ZMod 2, a + b = d - c → c + a = d + b) _ _ _ _ h
    · show v φ = v (sidePerm y φ)
      simp only [v, hR₁ φ]
      rw [sidePerm_apply, parity_sideFlip hs]
  let μ : τ × Fin 10 × ℕ → ZMod 2 := fun p =>
    if h : ∃ φ : CellFlag y, φ.pieceOf hcy' = p then v h.choose else 0
  have hμ : ∀ φ : CellFlag y, μ (φ.pieceOf hcy') = v φ := fun φ => by
    have h : ∃ ψ : CellFlag y, ψ.pieceOf hcy' = φ.pieceOf hcy' := ⟨φ, rfl⟩
    simp only [μ, dif_pos h]
    exact hv h.choose_spec
  have heven : Even (1 : ℤ) := HasEulerCharacteristic.even g hy hcy' hrev h1 hcy ho hco
    (μ := μ) fun p q a b i hab hp hq1 hq => by
      obtain ⟨he1, he2⟩ := thirdCorner_ne a b
      let u : CellFlag y :=
        ⟨p.1, a, b, thirdCorner a b, i, hab, he1.symm, he2.symm, hp.lt_arcSum⟩
      have hu : p = u.pieceOf hcy' := u.eq_pieceOf hcy' rfl hp
      have hu' : q = (g.sheetPerm hy u).pieceOf hcy' :=
        (g.sheetPerm hy u).eq_pieceOf hcy' hq1 hq
      rw [hu', hμ, show μ p = v u by rw [hu, hμ]]
      show R _ + s (g.faceAcross u.faceEdge).edge = _
      rw [hR₂, ha, ← add_assoc]
      rfl
  exact absurd heven (by decide)

end TetrahedralGluing

namespace TetrahedralGluing

open NormalSurface

variable {n : ℕ} (g : TetrahedralGluing (Fin n))

/-- **When normal spheres are vertex links, sphere coordinates have no connected summand without
octagon of Euler characteristic one.** -/
theorem not_hasEulerCharacteristic_one (hrev : g.HasNoReversedEdge)
    (hlink : ∀ d : Fin n × Fin 10 → ℕ, SolvesAll g.matchingEquations d → IsCompatible d →
      octagonCount d = 0 → g.IsConnectedCoordinates d → g.HasEulerCharacteristic d 2 →
        ∃ v, d = g.linkCoordinates v)
    (x c : Fin n × Fin 10 → ℕ) (hx : g.IsSphereCandidate x) (hxc : g.IsConnectedCoordinates x)
    (hcs : SolvesAll g.matchingEquations c) (hcc : g.IsConnectedCoordinates c)
    (hco : octagonCount c = 0) (hle : c ≤ x) : ¬ g.HasEulerCharacteristic c 1 := by
  intro h1
  have hc := (g.solvesAll_matchingEquations_iff c).1 hcs
  have hcomp : IsCompatible c := hx.2.1.mono hle
  have hoct : ∀ (d : Fin n × Fin 10 → ℕ) t (k : Fin 10), 7 ≤ k.val → d (t, k) ≤ octagonCount d := by
    intro d t k hk
    refine le_trans ?_ (Finset.single_le_sum (f := fun t => d (t, 7) + d (t, 8) + d (t, 9))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
    obtain rfl | rfl | rfl : k = 7 ∨ k = 8 ∨ k = 9 := by omega
    all_goals omega
  have ho : ∀ t (k : Fin 10), 7 ≤ k.val → c (t, k) = 0 := fun t k hk =>
    Nat.le_zero.1 (hco ▸ hoct c t k hk)
  rcases g.isConnectedCoordinates_two_nsmul_or hcc ho with hcon | hcoor
  · obtain ⟨v, hv⟩ := hlink (2 • c)
      ((g.solvesAll_matchingEquations_iff _).2 fun f b => by
        rw [two_nsmul]; exact g.arcSum_add_eq_partner hc hc f b)
      (fun t k l hk hl hne =>
        (hcomp t k l hk hl hne).imp (fun e => by simp [e]) fun e => by simp [e])
      (by rw [two_nsmul, octagonCount_add, hco]) hcon
      (by rw [two_nsmul]; exact HasEulerCharacteristic.add g hrev hc h1 h1)
    obtain ⟨⟨p, hp⟩, -⟩ := hcc
    have := congrFun hv p
    simp only [linkCoordinates, Pi.smul_apply, smul_eq_mul] at this
    split_ifs at this <;> omega
  · have hsum : c + (x - c) = x := funext fun i => Nat.add_sub_of_le (hle i)
    have hz := (g.solvesAll_matchingEquations_iff _).1 (hx.1.sub hcs hle)
    exact g.not_hasEulerCharacteristic_one_of_isCoorientable hrev (z := x - c) hc hz
      (hsum.symm ▸ hx.2.1) (hsum.symm ▸ fun t k hk => (hoct x t k hk).trans hx.2.2.1.le)
      (hsum.symm ▸ hxc) (hsum.symm ▸ hx.2.2.2) ho hcc hcoor h1

end TetrahedralGluing
